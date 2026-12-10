# Official CI kernel certificate: run 47138044513 on commit 5f68d14d

`kernel-certificate-run47138044513.zip` is the GitHub Actions artifact `kernel-certificate`
(artifact id 15743145360) from the push run of the workflow "Kernel certificate":

- Run: https://github.com/BenFrohman/periodic-navier-stokes-smooth-uniqueness/actions/runs/47138044513 (conclusion: success)
- Commit: 5f68d14d233b3274303a12e5752a0faa2bb35262 (main, "Merge pull request #2 from BenFrohman/ga50-ci-layout")
- Run date: 2026-12-03 09:23 CT (15:23 UTC)
- Artifact expires on GitHub: 2027-03-03
- Zip SHA-256: 1f439a67fcd7825c8618e79d674d1731e0d2808ae5d9e8efeeaa6cd5c99ca47c

The zip is committed byte-for-byte as GitHub produced it (downloaded from the artifact API; its
members were checked against `gh run download` of the same artifact). The Lean sources, lakefile,
lake-manifest.json and lean-toolchain at 5f68d14d are identical to those on `main` when this file was added.

Contents (8 files, unmodified; SHA-256 of each in `SHA256SUMS.txt`):
KernelCertificateAudit.lean, axioms.raw.txt, axioms.txt, build.log, environment.txt, leanchecker.txt, modules.txt, sorry-scan.txt.

Result lines, quoted from the files:
- environment.txt: `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- build.log: `Build completed successfully (8274 jobs).`
- sorry-scan.txt: `RESULT: 0 hits`
- axioms.txt: `AUDIT PASS: 125 theorems in 9 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- leanchecker.txt: `RESULT: 10 of 10 modules replayed through the kernel, 0 failures`

Why a zip and not the extracted files: the artifact's generated `KernelCertificateAudit.lean`
has no module header and is not a built module, so committing it extracted would put an
unbuilt `.lean` file in the tree. The zip keeps every artifact file exactly as CI produced it.

The older certificate files elsewhere in certificates/ (run 43937860208) are unchanged and kept as history.
