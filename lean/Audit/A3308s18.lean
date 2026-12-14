import Mathlib

set_option autoImplicit false

namespace Audit.A3308s18

noncomputable def claim_1 : Prop :=
  ∀ (m n : ℕ) (alpha : Fin m → ℝ) (beta : Fin n → ℝ)
    (lambda : Fin m → Fin n → ℝ)
    (alpha_pos : ∀ i, 0 < alpha i)
    (beta_pos : ∀ j, 0 < beta j)
    (lambda_pos : ∀ i j, 0 < lambda i j)
    (alpha_eq : ∀ i, alpha i = ∑ j, lambda i j)
    (beta_eq : ∀ j, beta j = ∑ i, lambda i j),
    (∏ i, Real.rpow (alpha i) (alpha i)) *
      (∏ j, Real.rpow (beta j) (beta j)) /
      (∏ i, ∏ j, Real.rpow (lambda i j) (lambda i j)) ^ 2 > 1

end Audit.A3308s18
