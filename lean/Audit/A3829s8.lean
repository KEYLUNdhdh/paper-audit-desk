import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s8

noncomputable def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (γ Rmax δ Cr CT : ℝ)
    (pibetaHat pi : S → A → ℝ)
    (dpiHat : S → ℝ) (cardD : S → ℝ)
    (r : S → A → ℝ) (J Jhat : (S → A → ℝ) → ℝ),
    γ ∈ Set.Ioo (0 : ℝ) 1 → δ ∈ Set.Ioo (0 : ℝ) 1 →
    (∀ s a, |r s a| ≤ Rmax) →
    |Jhat pi - J pi| ≤
      (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2) *
        ∑ s, dpiHat s * (Real.sqrt (Fintype.card A) / (cardD s) *
          Real.sqrt ((∑ a, pi s a * (pi s a / pibetaHat s a - 1)) + 1))

end Audit.A3829s8
