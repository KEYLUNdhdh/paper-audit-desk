import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s8

def claim_1 : Prop :=
  ∀ (p q a b : ℝ) (n : ℕ) (Ncover : ℝ → ℕ → ℝ)
    (α β : Type) (normp : α → ℝ) (normq : β → ℝ) (x : α) (w : β),
    2 ≤ p → 1 / p + 1 / q = 1 →
    normp x ≤ b → normq w ≤ a →
    ∀ γ : ℝ, 0 < γ →
      Real.logb 2 (Ncover γ n) ≤
        36 * (p - 1) * (a ^ 2 * b ^ 2 / γ ^ 2) *
          Real.logb 2 (2 * (Nat.ceil (4 * a * b / γ + 2) : ℝ) + 1)

end Audit.A3471s8
