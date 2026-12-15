import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3024s8

abbrev PlanePt := EuclideanSpace ℝ (Fin 2)
def ProperColouring (c : PlanePt → Fin 4) (V : Set PlanePt) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, dist x y = 1 → c x ≠ c y
def MonoTriple (c : PlanePt → Fin 4) (S : Set PlanePt) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x = c y ∧ c y = c z
def claim_1 : Prop :=
  ∀ (M W Vpts Hc EV EdgeAngles : Set PlanePt) (Angles : Set ℝ),
    EdgeAngles.ncard = 301 →
    W = EdgeAngles →
    M.ncard = 1345 →
    W ⊆ M →
    EV ⊆ Vpts →
    (∀ θ ∈ Angles, ∃ i ∈ Set.Icc (0 : ℤ) 5, ∃ j ∈ Set.Icc (-2 : ℤ) 2,
      θ = (i : ℝ) * Real.arcsin (Real.sqrt 3 / 2) + (j : ℝ) * Real.arcsin (1 / Real.sqrt 12)) →
    (∀ θ : ℝ, (∃ i ∈ Set.Icc (0 : ℤ) 5, ∃ j ∈ Set.Icc (-2 : ℤ) 2,
      θ = (i : ℝ) * Real.arcsin (Real.sqrt 3 / 2) + (j : ℝ) * Real.arcsin (1 / Real.sqrt 12)) → θ ∈ Angles) →
    (∀ p ∈ W, dist p (0 : PlanePt) ≤ Real.sqrt 3 ∧ ∃ a ∈ EV, ∃ b ∈ EV, p = a + b) →
    Hc.ncard = 7 →
    Hc ⊆ M →
    (0 : PlanePt) ∈ Hc →
    ∀ c : PlanePt → Fin 4, ProperColouring c M → ¬ MonoTriple c Hc

end Audit.A3024s8
