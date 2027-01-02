# Truth Gate

The Truth Gate is the final gate for public claims about this Lean development. The kernel certifies that a proof inhabits a proposition; it cannot certify that the proposition means what the paper says. The lock in `Semantics.lean` closes that gap.

- `formal_claim` is the conjunction of the three repository uniqueness theorems (`eq_of_same_data`, `pressureGradient_eq_of_same_data`, `pressure_sub_const_of_same_data`), stated with the repository predicates.
- `paper_claim` is an independent transcription of the paper's Theorem (Uniqueness of Velocity on [0, T)) and Theorem (Uniqueness of Pressure Gradient and Pressure up to a Spatial Constant), written with Mathlib primitives and unit-shift periodicity. It never refers to `formal_claim` or to the repository predicates. Its doc comment context (module docstring) carries the verbatim quote, the paper path and the paper sha256.
- `intended_correspondence : formal_claim ↔ paper_claim` is proved by translating the solution predicate in both directions. It is not `Iff.rfl`, and `paper_claim` is not definitionally equal to `formal_claim`.
- `paper_claim_holds` is obtained as `intended_correspondence.mp formal_claim_holds`.

The vacuity trap: if `paper_claim` were defined as `formal_claim`, the correspondence would be `Iff.rfl` and would prove nothing.

Run: `bash scripts/verify-lock.sh` (also run by `.github/workflows/truth-gate.yml` on GitHub-hosted runners). `truth-gate.lock.json` records the hashes of the lock region and the paper.

Scope: uniqueness only. Nothing here claims existence, regularity, or a solution of the Clay Millennium Navier--Stokes problem.

Changing a locked statement needs the author's explicit approval and a new lock.
