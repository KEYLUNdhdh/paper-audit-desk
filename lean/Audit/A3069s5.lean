import Mathlib

set_option autoImplicit false

namespace Audit.A3069s5

noncomputable def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (ε : ℝ), 0 < ε →
    ∃ L : ℝ, ∃ M : ℕ, ∃ φ : X → Fin M → ℝ,
      0 < L ∧ 0 < M ∧
      (∀ x i, φ x i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x y, ‖φ x - φ y‖ ≤ L * dist x y) ∧
      ∀ x y, ‖φ x - φ y‖ < 1 → dist x y < ε

end Audit.A3069s5
