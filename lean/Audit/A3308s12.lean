import Mathlib

set_option autoImplicit false

namespace Audit.A3308s12

noncomputable def CM (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ x : ℝ, 0 < x →
    (-1 : ℝ) ^ k * deriv^[k] f x ≥ 0

noncomputable def claim_1 : Prop :=
  ∀ (m n : ℕ) (alpha : Fin m → ℝ) (beta : Fin n → ℝ)
    (lambda : Fin m → Fin n → ℝ) (rho : ℝ)
    (alpha_pos : ∀ i, 0 < alpha i)
    (beta_pos : ∀ j, 0 < beta j)
    (lambda_pos : ∀ i j, 0 < lambda i j)
    (alpha_eq : ∀ i, alpha i = ∑ j, lambda i j)
    (beta_eq : ∀ j, beta j = ∑ i, lambda i j)
    (rho_le : rho ≤ 2),
    ∃ f : ℝ → ℝ,
      CM f ∧
      (∀ x, 0 < x →
        0 < deriv^[2] f x ∧
        deriv^[2] f x <
          (Real.pi ^ 2 / 6) *
            (∑ i, alpha i ^ 2 + ∑ j, beta j ^ 2 -
              rho * ∑ i, ∑ j, lambda i j ^ 2)) ∧
      (∀ y,
        0 < y ∧
          y < (Real.pi ^ 2 / 6) *
            (∑ i, alpha i ^ 2 + ∑ j, beta j ^ 2 -
              rho * ∑ i, ∑ j, lambda i j ^ 2) →
        ∃ x, 0 < x ∧ deriv^[2] f x = y)

end Audit.A3308s12
