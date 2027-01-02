/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Semantics

/-!
# Truth Gate kernel audit

Prints the axioms of the locked correspondence and the main uniqueness theorems, and checks that
`paper_claim` is not definitionally equal to `formal_claim`.
-/

open NSTorus.TruthGate
#check intended_correspondence
#print axioms intended_correspondence
#print axioms formal_claim_holds
#print axioms paper_claim_holds
#print axioms NSTorus.IsPeriodicSmoothSolutionOn.eq_of_same_data
#print axioms NSTorus.IsPeriodicSmoothSolutionOn.pressureGradient_eq_of_same_data
#print axioms NSTorus.IsPeriodicSmoothSolutionOn.pressure_sub_const_of_same_data
open Lean Elab Command Meta in
run_cmd Command.liftTermElabM do
  let f ← getConstInfo `NSTorus.TruthGate.formal_claim
  let p ← getConstInfo `NSTorus.TruthGate.paper_claim
  let some fv := f.value? | throwError "formal_claim has no value"
  let some pv := p.value? | throwError "paper_claim has no value"
  if ← Meta.isDefEq fv pv then
    IO.println "TRUTH GATE FAIL: paper_claim is definitionally equal to formal_claim"
  else
    IO.println "non-vacuity: paper_claim is not definitionally equal to formal_claim"
  IO.println "TRUTH GATE AUDIT DONE"
