import Mathlib

set_option autoImplicit false

namespace Audit.A3308s14

noncomputable def claim_1 : Prop :=
  ∀ (m n : ℕ) (alpha : Fin m → ℝ) (beta : Fin n → ℝ)
    (lambda : Fin m → Fin n → ℝ) (rho : ℝ)
    (alpha_pos : ∀ i, 0 < alpha i)
    (beta_pos : ∀ j, 0 < beta j)
    (lambda_pos : ∀ i j, 0 < lambda i j)
    (alpha_eq : ∀ i, alpha i = ∑ j, lambda i j)
    (beta_eq : ∀ j, beta j = ∑ i, lambda i j)
    (rho_lt : rho < 2),
    ∃ f g : ℝ → ℝ,
      (∀ x, 0 < x → g x = deriv f x / f x) ∧
      (∀ x y, 0 < x → 0 < y → deriv g x ≥ 0) ∧
      (∀ x y, 0 < x → 0 < y → deriv^[2] g x ≤ 0) ∧
      (∀ y,
        -0.57721566 * (2 - rho) * (∑ i, ∑ j, lambda i j) < y →
        ∃ x, 0 < x ∧ g x = y) ∧
      (∀ x, 0 < x →
        -0.57721566 * (2 - rho) * (∑ i, ∑ j, lambda i j) ≤ g x)

end Audit.A3308s14
