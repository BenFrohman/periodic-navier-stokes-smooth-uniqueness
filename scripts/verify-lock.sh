#!/usr/bin/env bash
# Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Benjamin Stanley Frohman
#
# Truth Gate verification for the semantics lock in Semantics.lean.
# Fails on: a missing Semantics.lean or intended_correspondence, a failed build, sorry/admit/
# native_decide/custom axioms in the sources, a paper_claim that references or aliases
# formal_claim, a correspondence proved by Iff.rfl or rfl, a paper_claim definitionally equal to
# formal_claim, a missing verbatim quote or paper sha256, a paper sha256 that does not match the
# paper file, or nonstandard axioms in intended_correspondence or paper_claim_holds.
set -uo pipefail
cd "$(dirname "$0")/.."
mkdir -p truth-gate-report
fail=0
bad() { echo "TRUTH GATE FAIL: $*"; fail=1; }

echo "== 1/5 static lock checks"
python3 - <<'PY' > truth-gate-report/static.txt 2>&1
import hashlib, json, re, sys
ok = True
def bad(m):
    global ok
    ok = False
    print("TRUTH GATE FAIL: " + m)
src = open("Semantics.lean", encoding="utf-8").read()
lock = json.load(open("truth-gate.lock.json", encoding="utf-8"))
m = re.search(r"-- TRUTH-GATE LOCK BEGIN\n(.*?)-- TRUTH-GATE LOCK END", src, re.S)
if not m:
    bad("lock region markers missing"); sys.exit(1)
region = m.group(1)
h = hashlib.sha256(region.encode()).hexdigest()
if h != lock["lock_region_sha256"]:
    bad("lock region changed: %s != locked %s" % (h, lock["lock_region_sha256"]))
else:
    print("lock region sha256 matches:", h)
for name in ("formal_claim", "paper_claim", "intended_correspondence"):
    if not re.search(r"\b(def|theorem)\s+" + name + r"\b", region):
        bad(name + " missing from lock region")
pm = re.search(r"\ndef paper_claim : Prop :=\n(.*?)\n\n", region, re.S)
if not pm:
    bad("paper_claim definition not found")
else:
    body = pm.group(1)
    if re.search(r"\bformal_claim\b", body):
        bad("paper_claim references formal_claim")
    repo_props = ["IsPeriodicSmoothSolutionOn", "IsPeriodicSmoothSolutionIcc", "IsZ3Periodic",
                  "convective", "laplacian", "pressureGradient", "VelocityField",
                  "TimeDependentVelocity", "TimeDependentPressure", "T3"]
    used = [p for p in repo_props if re.search(r"\b" + p + r"\b", body)]
    if used:
        bad("paper_claim reuses repository Props: " + ", ".join(used))
    if "paperSolutionOn" not in body:
        bad("paper_claim does not use the paper-side transcription paperSolutionOn")
cm = re.search(r"theorem intended_correspondence.*?:=\s*(.*?)\n\n", region, re.S)
if not cm:
    bad("intended_correspondence not found")
elif re.search(r"\b(Iff\.rfl|rfl)\b", cm.group(1)):
    bad("correspondence proved by Iff.rfl or rfl")
if "PAPER_QUOTE_BEGIN" not in src or "PAPER_QUOTE_END" not in src:
    bad("verbatim paper quote missing")
else:
    q = src.split("PAPER_QUOTE_BEGIN", 1)[1].split("PAPER_QUOTE_END", 1)[0].strip()
    if len(q) < 200:
        bad("paper quote too short")
    else:
        print("verbatim quote present (%d chars)" % len(q))
hm = re.search(r"PAPER_SHA256:\s*([0-9a-f]{64})", src)
paper = lock["paper_path"]
ph = hashlib.sha256(open(paper, "rb").read()).hexdigest()
if not hm:
    bad("PAPER_SHA256 missing from Semantics.lean")
elif hm.group(1) != ph or lock["paper_sha256"] != ph:
    bad("paper sha256 mismatch: file %s, Semantics %s, lock %s" % (ph, hm.group(1) if hm else None, lock["paper_sha256"]))
else:
    print("paper sha256 matches:", ph)
print("STATIC", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
PY
rc=$?; cat truth-gate-report/static.txt; [ $rc -eq 0 ] || fail=1

echo "== 2/5 source scan (sorry / admit / native_decide / axiom)"
python3 certificates/tools/sorry_scan.py > truth-gate-report/sorry-scan.txt 2>&1; rc=$?
tail -3 truth-gate-report/sorry-scan.txt; [ $rc -eq 0 ] || bad "source scan failed"

echo "== 3/5 lake build (library and Semantics)"
lake build > truth-gate-report/build.log 2>&1; rc=$?; tail -2 truth-gate-report/build.log
[ $rc -eq 0 ] || bad "lake build failed"
mkdir -p .lake/build/lib/lean
lake env lean -o .lake/build/lib/lean/Semantics.olean Semantics.lean > truth-gate-report/build-semantics.log 2>&1; rc=$?
cat truth-gate-report/build-semantics.log
[ $rc -eq 0 ] || bad "Semantics.lean failed to compile"
if grep -q "declaration uses 'sorry'" truth-gate-report/build.log truth-gate-report/build-semantics.log; then bad "sorry in build"; fi

echo "== 4/5 kernel audit (#print axioms) and non-vacuity"
lake env lean scripts/TruthGateAudit.lean > truth-gate-report/audit.txt 2>&1
cat truth-gate-report/audit.txt
grep -q "TRUTH GATE AUDIT DONE" truth-gate-report/audit.txt || bad "audit did not finish"
grep -q "TRUTH GATE FAIL" truth-gate-report/audit.txt && bad "audit reported a failure"
grep -q "non-vacuity: paper_claim is not definitionally equal" truth-gate-report/audit.txt || bad "non-vacuity check missing"
grep -q "sorryAx" truth-gate-report/audit.txt && bad "sorryAx present"
python3 - <<'PY' || fail=1
import re
allowed = {"propext", "Classical.choice", "Quot.sound"}
text = open("truth-gate-report/audit.txt", encoding="utf-8").read()
need = ["NSTorus.TruthGate.intended_correspondence", "NSTorus.TruthGate.paper_claim_holds",
        "NSTorus.TruthGate.formal_claim_holds"]
ok = True
for n in need:
    m = re.search(r"'" + re.escape(n) + r"' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
    if not m:
        print("TRUTH GATE FAIL: no axiom report for", n); ok = False; continue
    axs = [a.strip() for a in (m.group(2) or "").split(",") if a.strip()]
    extra = [a for a in axs if a not in allowed]
    if extra:
        print("TRUTH GATE FAIL: nonstandard axioms in", n, extra); ok = False
    else:
        print("axioms ok:", n, axs)
raise SystemExit(0 if ok else 1)
PY

echo "== 5/5 verdict"
if [ $fail -eq 0 ]; then
  echo "TRUTH GATE PASS at $(git rev-parse HEAD 2>/dev/null || echo unknown)"
else
  echo "TRUTH GATE FAIL at $(git rev-parse HEAD 2>/dev/null || echo unknown)"
fi
exit $fail

