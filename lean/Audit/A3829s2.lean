import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s2

noncomputable def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (γ α : ℝ)
    (rho : S → ℝ) (pibetaHat pibeta pistar : S → A → ℝ)
    (QhatPi : S → A → ℝ) (VhatPi : S → ℝ) (r : S → A → ℝ)
    (T : S → S → A → ℝ) (pi0 : S → A → ℝ)
    (Jhat : (S → A → ℝ) → ℝ) (dpi : (S → A → ℝ) → S → ℝ),
    γ ∈ Set.Ioo (0 : ℝ) 1 →
    (∀ s, VhatPi s = ∑ a, pi0 s a * QhatPi s a) →
    (∀ s a, QhatPi s a = r s a + γ * ∑ s', T s' s a * ∑ a', pi0 s' a' * QhatPi s' a') →
    ∀ π : S → A → ℝ,
      ((∀ π' : S → A → ℝ, ∑ s, rho s * ∑ a, π' s a * QhatPi s a ≤
          ∑ s, rho s * ∑ a, π s a * QhatPi s a) →
       ((∀ π' : S → A → ℝ, Jhat π' - α / (1 - γ) * ∑ s, dpi π' s *
          ∑ a, π' s a * (π' s a / pibetaHat s a - 1) ≤
          Jhat π - α / (1 - γ) * ∑ s, dpi π s *
          ∑ a, π s a * (π s a / pibeta s a - 1)) →
        (∀ π' : S → A → ℝ, ∑ s, rho s * ∑ a, π' s a * QhatPi s a ≤
          ∑ s, rho s * ∑ a, π s a * QhatPi s a) ∧
        (∀ π' : S → A → ℝ, Jhat π' - α / (1 - γ) * ∑ s, dpi π' s *
          ∑ a, π' s a * (π' s a / pibetaHat s a - 1) ≤
          Jhat π - α / (1 - γ) * ∑ s, dpi π s *
          ∑ a, π s a * (π s a / pibetaHat s a - 1))))

end Audit.A3829s2
