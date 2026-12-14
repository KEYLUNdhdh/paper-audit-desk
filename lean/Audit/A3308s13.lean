import Mathlib

set_option autoImplicit false

namespace Audit.A3308s13

noncomputable def CM (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ x : ℝ, 0 < x →
    (-1 : ℝ) ^ k * deriv^[k] f x ≥ 0

noncomputable def Bernstein (f : ℝ → ℝ) : Prop :=
  CM (fun x => deriv f x)

noncomputable def claim_1 : Prop :=
  ∀ (m n : ℕ) (alpha : Fin m → ℝ) (beta : Fin n → ℝ)
    (lambda : Fin m → Fin n → ℝ)
    (alpha_pos : ∀ i, 0 < alpha i)
    (beta_pos : ∀ j, 0 < beta j)
    (lambda_pos : ∀ i j, 0 < lambda i j)
    (alpha_eq : ∀ i, alpha i = ∑ j, lambda i j)
    (beta_eq : ∀ j, beta j = ∑ i, lambda i j),
    ∃ f g : ℝ → ℝ,
      (∀ x, 0 < x → g x = deriv f x / f x) ∧
      Bernstein g ∧
      (∀ x, 0 < x → 0 < g x ∧
        g x < Real.log
          ((∏ i, Real.rpow (alpha i) (alpha i)) *
            (∏ j, Real.rpow (beta j) (beta j)) /
            (∏ i, ∏ j, Real.rpow (lambda i j) (lambda i j)) ^ 2)) ∧
      (∀ y,
        0 < y ∧
          y < Real.log
            ((∏ i, Real.rpow (alpha i) (alpha i)) *
              (∏ j, Real.rpow (beta j) (beta j)) /
              (∏ i, ∏ j, Real.rpow (lambda i j) (lambda i j)) ^ 2) →
        ∃ x, 0 < x ∧ g x = y)

end Audit.A3308s13
