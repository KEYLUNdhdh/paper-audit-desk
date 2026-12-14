import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s10

noncomputable def claim_1 : Prop :=
  ∀ {X : Type} [Fintype X] (Ψ : Set (X → ℝ)),
    (∀ φ ∈ Ψ, ∀ x, φ x ∈ Set.Icc (-2) 2) →
    ∀ ε : ℝ, 0 < ε →
    ∀ (r : ℕ) (ψ : Fin r → X → ℝ),
      (∀ i, ψ i ∈ convexHull ℝ Ψ) →
      ∃ (d : ℕ) (M : ℝ), ∃ ω : X → ℝ,
        (∃ ζ ∈ convexHull ℝ {w : X → ℝ | ∃ (j : ℕ), j ≤ d ∧ ∃ (s : Bool) (φ : Fin j → X → ℝ), (∀ i, φ i ∈ Ψ) ∧ w = fun x => (if s then -1 else 1) * ∏ i, φ i x}, ω = fun x => M * ζ x) ∧
        ∀ x, |max 0 (⨆ i, ψ i x) - ω x| < ε

end Audit.A3450s10
