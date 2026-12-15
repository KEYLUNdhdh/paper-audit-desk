import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s6

noncomputable def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (γ Rmax δ Cr CT α : ℝ)
    (dbeta : S → ℝ) (pibetaHat pistar : S → A → ℝ)
    (dstarHat : S → ℝ) (cardD : S → ℝ)
    (r : S → A → ℝ) (J Jhat : (S → A → ℝ) → ℝ),
    γ ∈ Set.Ioo (0 : ℝ) 1 → δ ∈ Set.Ioo (0 : ℝ) 1 →
    (∀ s a, |r s a| ≤ Rmax) →
    (∀ π : S → A → ℝ, (∀ π' : S → A → ℝ,
      Jhat π' - α / (1 - γ) * ∑ s, dstarHat s * ∑ a,
        π' s a * (π' s a / pibetaHat s a - 1) ≤
      Jhat π - α / (1 - γ) * ∑ s, dstarHat s * ∑ a,
        π s a * (π s a / pibetaHat s a - 1)) → π = pistar) →
    ∀ π : S → A → ℝ, π = pistar →
      J pistar ≥ J pibetaHat - (2 * (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2) *
        ∑ s, dstarHat s * (Real.sqrt (Fintype.card A) / Real.sqrt (cardD s) *
          Real.sqrt ((∑ a, pistar s a * (pistar s a / pibetaHat s a - 1)) + 1)) -
        (Jhat pistar - Jhat pibetaHat)) ∧
      Jhat pistar - Jhat pibetaHat ≥
        α / (1 - γ) * ∑ s, dstarHat s * ∑ a,
          pistar s a * (pistar s a / pibetaHat s a - 1)

end Audit.A3829s6
