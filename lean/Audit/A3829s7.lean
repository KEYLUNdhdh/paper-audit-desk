import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s7

noncomputable def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (γ Rmax δ Cr CT α : ℝ)
    (pibetaHat pistar : S → A → ℝ)
    (dstarHat : S → ℝ) (cardD : S → ℝ)
    (r : S → A → ℝ) (J Jhat : (S → A → ℝ) → ℝ),
    γ ∈ Set.Ioo (0 : ℝ) 1 → δ ∈ Set.Ioo (0 : ℝ) 1 →
    (∀ s a, |r s a| ≤ Rmax) →
    J pistar ≥ J pibetaHat -
      2 * (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2) *
        ∑ s, dstarHat s * (Real.sqrt (Fintype.card A) / Real.sqrt (cardD s) *
          Real.sqrt ((∑ a, pistar s a * (pistar s a / pibetaHat s a - 1)) + 1)) +
      α / (1 - γ) * ∑ s, dstarHat s * ∑ a,
        pistar s a * (pistar s a / pibetaHat s a - 1)

end Audit.A3829s7
