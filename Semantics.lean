/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import NSTorusUniqueness.Uniqueness

/-!
# Truth Gate: semantics lock

PAPER_PATH: paper/periodic-navier-stokes-smooth-uniqueness-paper.tex
PAPER_SECTION: Section "Main Uniqueness Theorems and Bridge to frohmanian-tether-sdiff", Theorem (Uniqueness of Velocity on [0, T)) and Theorem (Uniqueness of Pressure Gradient and Pressure up to a Spatial Constant), read with Definition (Classical Z^3-Periodic Navier-Stokes Solution)
PAPER_SHA256: 48ecd6ee3f3d157c0d3d577c902060c487ad71c97ab3508d61c4bddf04ef87a3

Locked paper claim, quoted verbatim:

PAPER_QUOTE_BEGIN
Theorem (Uniqueness of Velocity on [0, T)). Let T > 0, nu >= 0, and let u_0 : R^3 -> R^3.
Suppose (u_1, p_1) and (u_2, p_2) are both classical Z^3-periodic solutions on [0, T) with
initial velocity u_0, that is, both satisfy IsPeriodicSmoothSolutionOn nu T u0, so that in
particular they agree at t = 0: u_1(0,x) = u_2(0,x) = u_0(x) for all x in R^3. Then
  u_1(t,x) = u_2(t,x)  for all t in [0, T) and all x in R^3.

Theorem (Uniqueness of Pressure Gradient and Pressure up to a Spatial Constant). Under the
hypotheses of Theorem (Uniqueness of Velocity on [0, T)):
  1. grad p_1(t,x) = grad p_2(t,x) for all t in [0, T) and x in R^3.
  2. For every t in [0, T), there exists c in R (namely c = p_1(t,0) - p_2(t,0)) such that
     p_1(t,x) - p_2(t,x) = c for all x in R^3.
PAPER_QUOTE_END

Reading of the paper's terms:
* the carrier is R^3, represented by EuclideanSpace R (Fin 3); a field on the torus is a field
  on R^3 that is Z^3-periodic, written here as invariance under the three unit shifts x + e_j;
* "classical" means jointly C^infty on [0, T) x R^3 (ContDiffOn), with the time derivative
  taken within [0, infty) (one-sided at t = 0);
* (u . grad) u is the Frechet derivative of u(t) in the direction u(t, x); Delta is the sum of
  the second partial derivatives along the standard basis; grad p is Mathlib's gradient;
  div u = sum_i partial_i u_i;
* the Lean development encodes the unforced equation (external forcing f = 0); the paper's
  statement is read for that equation;
* "two solutions with the same initial velocity" is written as both solutions agreeing with
  one initial field u_0 at t = 0.

formal_claim is the conjunction of the three repository theorems
IsPeriodicSmoothSolutionOn.eq_of_same_data,
IsPeriodicSmoothSolutionOn.pressureGradient_eq_of_same_data and
IsPeriodicSmoothSolutionOn.pressure_sub_const_of_same_data, stated with the repository
predicates. paper_claim is written directly from the quote above with Mathlib primitives and
never refers to formal_claim or to the repository predicates. The correspondence is proved by
translating the solution predicate (unfolding the operators and converting lattice periodicity
into unit-shift periodicity), turning function equality into pointwise equality, and turning
"the difference is constant on R^3" into "there is a constant c". It is not Iff.rfl.

Scope: uniqueness of classical periodic solutions only. Nothing here asserts existence or
smoothness, and nothing here addresses the Clay Millennium Navier-Stokes problem.
-/

open Set InnerProductSpace
open scoped RealInnerProductSpace ContDiff Gradient

namespace NSTorus

namespace TruthGate

-- TRUTH-GATE LOCK BEGIN

/-- The repository statement: for viscosity nu >= 0, any two solutions of class
IsPeriodicSmoothSolutionOn nu T u_0 with the same initial velocity u_0 have the same velocity,
the same pressure gradient, and pressures that differ by a spatially constant amount on [0, T). -/
def formal_claim : Prop :=
  ∀ (ν T : ℝ) (u₀ : VelocityField) (u v : TimeDependentVelocity) (p q : TimeDependentPressure),
    0 ≤ ν →
    IsPeriodicSmoothSolutionOn ν T u₀ u p →
    IsPeriodicSmoothSolutionOn ν T u₀ v q →
    (∀ t ∈ Ico (0 : ℝ) T, u t = v t) ∧
    (∀ t ∈ Ico (0 : ℝ) T, ∀ x, pressureGradient (p t) x = pressureGradient (q t) x) ∧
    (∀ t ∈ Ico (0 : ℝ) T, ∀ x y, p t x - q t x = p t y - q t y)

/-- Paper-side classical Z^3-periodic solution of the unforced incompressible Navier-Stokes
equations on [0, T) with initial velocity u_0, written out from the paper's definition with
Mathlib primitives and unit-shift periodicity. -/
def paperSolutionOn (ν T : ℝ) (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => u z.1 z.2)
      (Ico (0 : ℝ) T ×ˢ univ) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => p z.1 z.2)
      (Ico (0 : ℝ) T ×ˢ univ) ∧
  (∀ t ∈ Ico (0 : ℝ) T, ∀ x,
    derivWithin (fun s => u s x) (Ici 0) t + fderiv ℝ (u t) x (u t x) + ∇ (p t) x =
        ν • ∑ i : Fin 3,
          fderiv ℝ (fun y => fderiv ℝ (u t) y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1) ∧
      ∑ i : Fin 3, fderiv ℝ (fun y => u t y i) x (EuclideanSpace.single i 1) = 0) ∧
  (∀ x, u 0 x = u₀ x) ∧
  (∀ t ∈ Ico (0 : ℝ) T, ∀ x (j : Fin 3),
    u t (x + EuclideanSpace.single j 1) = u t x ∧
      p t (x + EuclideanSpace.single j 1) = p t x)

/-- The paper's claim, transcribed from the quoted theorems: for nu >= 0, two classical
Z^3-periodic solutions of the (unforced) 3D incompressible Navier-Stokes equations on [0, T)
with the same initial velocity have identical velocities, identical pressure gradients, and,
at each time t in [0, T), pressures differing by a constant c(t). -/
def paper_claim : Prop :=
  ∀ (ν T : ℝ) (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
    0 ≤ ν →
    paperSolutionOn ν T u₀ u₁ p₁ →
    paperSolutionOn ν T u₀ u₂ p₂ →
    (∀ t ∈ Ico (0 : ℝ) T, ∀ x, u₁ t x = u₂ t x) ∧
    (∀ t ∈ Ico (0 : ℝ) T, ∀ x, ∇ (p₁ t) x = ∇ (p₂ t) x) ∧
    (∀ t ∈ Ico (0 : ℝ) T, ∃ c : ℝ, ∀ x, p₁ t x - p₂ t x = c)

/-- The repository solution predicate agrees with the paper-side transcription. -/
theorem solution_iff (ν T : ℝ) (u₀ : VelocityField) (u : TimeDependentVelocity)
    (p : TimeDependentPressure) :
    IsPeriodicSmoothSolutionOn ν T u₀ u p ↔ paperSolutionOn ν T u₀ u p := by
  unfold IsPeriodicSmoothSolutionOn paperSolutionOn convective laplacian div pressureGradient
  constructor
  · rintro ⟨hu, hp, hns, h0, hper⟩
    refine ⟨hu, hp, hns, fun x => by rw [h0], ?_⟩
    intro t ht x j
    obtain ⟨hpu, hpp⟩ := hper t ht
    exact ⟨(isZ3Periodic_iff_unit_shifts (u t)).1 hpu j x,
      (isZ3Periodic_iff_unit_shifts (p t)).1 hpp j x⟩
  · rintro ⟨hu, hp, hns, h0, hper⟩
    refine ⟨hu, hp, hns, funext h0, ?_⟩
    intro t ht
    exact ⟨(isZ3Periodic_iff_unit_shifts (u t)).2 fun j x => (hper t ht x j).1,
      (isZ3Periodic_iff_unit_shifts (p t)).2 fun j x => (hper t ht x j).2⟩

/-- The formal statement implies the paper's claim. -/
theorem formal_to_paper : formal_claim → paper_claim := by
  intro h ν T u₀ u₁ u₂ p₁ p₂ hν h₁ h₂
  obtain ⟨hvel, hgrad, hconst⟩ :=
    h ν T u₀ u₁ u₂ p₁ p₂ hν ((solution_iff ν T u₀ u₁ p₁).2 h₁) ((solution_iff ν T u₀ u₂ p₂).2 h₂)
  refine ⟨fun t ht x => by rw [hvel t ht], hgrad, fun t ht => ⟨p₁ t 0 - p₂ t 0, fun x => ?_⟩⟩
  exact hconst t ht x 0

/-- The paper's claim implies the formal statement. -/
theorem paper_to_formal : paper_claim → formal_claim := by
  intro h ν T u₀ u v p q hν hu hv
  obtain ⟨hvel, hgrad, hconst⟩ :=
    h ν T u₀ u v p q hν ((solution_iff ν T u₀ u p).1 hu) ((solution_iff ν T u₀ v q).1 hv)
  refine ⟨fun t ht => funext fun x => hvel t ht x, hgrad, fun t ht x y => ?_⟩
  obtain ⟨c, hc⟩ := hconst t ht
  rw [hc x, hc y]

/-- The formal statement corresponds to the paper's claim. Both directions transport along
solution_iff; neither side is assumed, and the proof is not Iff.rfl. -/
theorem intended_correspondence : formal_claim ↔ paper_claim :=
  ⟨formal_to_paper, paper_to_formal⟩

-- TRUTH-GATE LOCK END

/-- The repository theorems prove formal_claim. -/
theorem formal_claim_holds : formal_claim := by
  intro ν T u₀ u v p q hν hu hv
  exact ⟨hu.eq_of_same_data hν hv, hu.pressureGradient_eq_of_same_data hν hv,
    hu.pressure_sub_const_of_same_data hν hv⟩

/-- The paper's claim, transported across the correspondence. -/
theorem paper_claim_holds : paper_claim :=
  intended_correspondence.mp formal_claim_holds

#print axioms intended_correspondence
#print axioms paper_claim_holds

end TruthGate

end NSTorus
