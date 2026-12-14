import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s8

noncomputable def claim_1 : Prop :=
  ∀ (d : ℕ) (p q a b : ℝ)
    (normP normQ : (Fin d → ℝ) → ℝ)
    (x w : Fin d → ℝ) (n : ℕ)
    (cov : ℝ → ℕ → ℝ),
    2 ≤ p →
    1 / p + 1 / q = 1 →
    normP x ≤ b →
    normQ w ≤ a →
    ∀ γ : ℝ, 0 < γ →
      Real.logb 2 (cov γ n) ≤
        36 * (p - 1) * (a ^ 2 * b ^ 2 / γ ^ 2) *
          Real.logb 2 (2 * (Nat.ceil (4 * a * b / γ + 2) : ℝ) + 1)

end Audit.A3471s8
