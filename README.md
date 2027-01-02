# periodic-navier-stokes-smooth-uniqueness

[![Kernel certificate](https://github.com/BenFrohman/periodic-navier-stokes-smooth-uniqueness/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/periodic-navier-stokes-smooth-uniqueness/actions/workflows/kernel-certificate.yml) [![Layout and headers](https://github.com/BenFrohman/periodic-navier-stokes-smooth-uniqueness/actions/workflows/layout.yml/badge.svg?branch=main)](https://github.com/BenFrohman/periodic-navier-stokes-smooth-uniqueness/actions/workflows/layout.yml) [![Lean header](https://github.com/BenFrohman/periodic-navier-stokes-smooth-uniqueness/actions/workflows/lean-header.yml/badge.svg?branch=main)](https://github.com/BenFrohman/periodic-navier-stokes-smooth-uniqueness/actions/workflows/lean-header.yml) [![Lean verify](https://github.com/BenFrohman/periodic-navier-stokes-smooth-uniqueness/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/BenFrohman/periodic-navier-stokes-smooth-uniqueness/actions/workflows/verify.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![Zenodo DOI](https://img.shields.io/badge/Zenodo%20DOI-pending%20Depositor-lightgrey)](paper/periodic-navier-stokes-smooth-uniqueness-paper.pdf) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

Author: [Benjamin Stanley Frohman](https://orcid.org/0009-0006-7068-3718) (ORCID 0009-0006-7068-3718). Licensed under [Apache-2.0](LICENSE); see [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff).


## Current official CI kernel certificate

[certificates/kernel-certificate-run47138044513-5f68d14d/](certificates/kernel-certificate-run47138044513-5f68d14d/) holds the unmodified CI artifact from [run 47138044513](https://github.com/BenFrohman/periodic-navier-stokes-smooth-uniqueness/actions/runs/47138044513) on commit `5f68d14d` (main), whose Lean sources match this branch. Quoted from its files:
- `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- `Build completed successfully (8274 jobs).`
- `RESULT: 0 hits`
- `AUDIT PASS: 125 theorems in 9 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- `RESULT: 10 of 10 modules replayed through the kernel, 0 failures`

The earlier certificate files in `certificates/` (run 43937860208) are kept unchanged as history.

## Kernel certificate

[certificates/CERTIFICATE.md](certificates/CERTIFICATE.md): commit `8c69231`, `leanprover/lean4:v4.30.0-rc1`. `lake build` passes; the sorry/axiom scan finds 0 hits; **125 theorems depend only on `propext`, `Classical.choice`, `Quot.sound`**; 10 of 10 modules replayed through the kernel, 0 failures ([CI run](https://github.com/BenFrohman/periodic-navier-stokes-smooth-uniqueness/actions/runs/43937860208)).

Lean 4 / Mathlib proof, kernel-checked, of the **uniqueness of classical (C^∞) ℤ³-periodic
solutions of the incompressible Navier–Stokes equations** with the same initial velocity, by the
energy method and Grönwall's inequality. Uses only the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`); no `sorry`, no `native_decide`, no axiom declarations.

This is a classical theorem (energy uniqueness: Serrin 1963; Temam 1995; Constantin–Foias 1988;
Robinson–Rodrigo–Sadowski 2016). The contribution is the complete formalization. It does **not**
address existence or global regularity.

## Main theorem (`NSTorusUniqueness/Uniqueness.lean`)

```lean
theorem NSTorus.IsPeriodicSmoothSolutionOn.eq_of_same_data {ν T : ℝ} {u₀ : VelocityField}
    {u v : TimeDependentVelocity} {p q : TimeDependentPressure} (hν : 0 ≤ ν)
    (hu : IsPeriodicSmoothSolutionOn ν T u₀ u p) (hv : IsPeriodicSmoothSolutionOn ν T u₀ v q) :
    ∀ t ∈ Set.Ico (0 : ℝ) T, u t = v t
```

plus `pressureGradient_eq_of_same_data` (∇p = ∇q) and `pressure_sub_const_of_same_data`
(p(t) − q(t) is constant in space). `IsPeriodicSmoothSolutionOn` is a verbatim copy of the class
in `BenFrohman/frohmanian-tether-sdiff` (`FrohmanianTether/ClayStatements.lean`); see
`bridge/SdiffBridge.lean` for the `rfl` check against the compiled sdiff definitions.

## Milestones

* **M1, periodic calculus on the unit cell** (`CellIntegral.lean`, `FieldIdentities.lean`,
  `Energy.lean`, `Main.lean`): ∫ ∂ₖφ = 0; ∫⟨w,(a·∇)w⟩ = 0 for div a = 0; ∫⟨w,∇π⟩ = 0 for
  div w = 0; ∫⟨w,Δw⟩ = −∫Σₖ|∂ₖw|² ≤ 0; d/dt ∫|w|² = ∫2⟨w,∂ₜw⟩; and the energy inequality
  ∫2⟨w,∂ₜw⟩ ≤ 2C∫|w|² for ‖∇v‖ ≤ C. Stated both for the iterated integral `cellIntegral` and for
  Mathlib's Lebesgue integral `∫ x in unitCube, _` (`cellIntegral_eq_setIntegral_unitCube`).
* **M2, uniqueness** (`Uniqueness.lean`): Grönwall via Mathlib
  `le_gronwallBound_of_liminf_deriv_right_le`.

## Verify (one command)

```
git clone https://github.com/BenFrohman/periodic-navier-stokes-smooth-uniqueness
cd periodic-navier-stokes-smooth-uniqueness
bash scripts/verify.sh
```

`scripts/verify.sh` fetches the prebuilt Mathlib cache, runs `lake build`, scans the sources for
`sorry`/`admit`/`native_decide`/`axiom`, and runs `AxiomAudit.lean` (a `#print axioms` for the 22
headline theorems plus a strict audit of every declaration in the `NSTorus` namespace). It needs
`elan` on the `PATH`; CI (`.github/workflows/verify.yml`) runs the same script.

Pins:

* Lean toolchain: `leanprover/lean4:v4.30.0-rc1` (`lean-toolchain`)
* Mathlib: `0c154d67103f74be3a0f2c509f72ccbf5be9f2a7` (`lake-manifest.json`, input rev `v4.30.0-rc1`)

These are the same pins as `BenFrohman/frohmanian-tether-sdiff`.

Axiom output (end of `scripts/verify.sh`, from a clean build):

```
Build completed successfully (8274 jobs).
OK: no sorry/admit/native_decide/axiom declarations
'NSTorus.IsPeriodicSmoothSolutionOn.eq_of_same_data' depends on axioms: [propext, Classical.choice, Quot.sound]
...
AUDIT PASS: 168 NSTorus declarations; only propext, Classical.choice, Quot.sound
AXIOM AUDIT PASS: 22 theorems, only propext, Classical.choice, Quot.sound
VERIFY OK
```

## Bridge to frohmanian-tether-sdiff

`bridge/SdiffBridge.lean` is not part of the default build, because this project depends on
Mathlib alone. It checks by `rfl`, against the compiled sdiff definitions, that `convective`,
`laplacian`, `div`, `pressureGradient`, `latticeVec`, `unitCube`, `IsZ3Periodic` and
`IsPeriodicSmoothSolutionOn` are the sdiff definitions. It also proves
`sdiff_periodic_smooth_solution_unique` for the sdiff predicate.

## Provenance

`IteratedIntegral.lean`, `Clamp.lean` and parts of `CellIntegral.lean`, `FieldIdentities.lean`
and `Energy.lean` are ported from the author's `BenFrohman/weighted-enstrophy-identities`
(`1df4652`) and `BenFrohman/periodic-ns-classical-continuation`, which proved the same energy
estimate for the `fefferman-clay-navier-stokes` solution class on a closed interval `[0, T]`.
This project retargets the argument to the `frohmanian-tether-sdiff` class (half-open `[0, T)`,
one-sided `derivWithin … (Ici 0)`), depends on Mathlib alone, and adds the Lebesgue-integral
statements and pressure uniqueness.

© 2026 Benjamin Stanley Frohman. Apache 2.0.

## Paper and Certificate

- **Full Paper (LaTeX + Lean 4):** [`paper/periodic-navier-stokes-smooth-uniqueness-paper.pdf`](paper/periodic-navier-stokes-smooth-uniqueness-paper.pdf)
- **Pure Lean 4 Source & CI Certificate:** [`paper/periodic-navier-stokes-smooth-uniqueness-lean-certificate.pdf`](paper/periodic-navier-stokes-smooth-uniqueness-lean-certificate.pdf)
- **Signed Manifest:** [`paper/SHA256SUMS`](paper/SHA256SUMS) and [`paper/SHA256SUMS.sig`](paper/SHA256SUMS.sig) (see [`paper/VERIFY_SIGNATURE.md`](paper/VERIFY_SIGNATURE.md))
- **Zenodo Paper DOI:** *Pending Zenodo Depositor publication (badge above will be updated once minted).*
- **License:** Paper licensed under CC BY 4.0 (© 2027 Benjamin Stanley Frohman); code licensed under Apache-2.0. Grok AI helped with scaffolding, not as a co-author.
