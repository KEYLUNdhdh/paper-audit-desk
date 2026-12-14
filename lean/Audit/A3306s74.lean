import Mathlib

set_option autoImplicit false

namespace Audit.A3306s74

def T : ℕ → ℕ → ℚ
  | _, 0 => 0
  | 0, _ => 0
  | n + 1, k + 1 =>
      if (n + k + 2) % 2 = 0 then
        (2 : ℚ) * T n (k + 1) + (k + 1) * T (n + 1) k
      else
        0

def claim_1 : Prop :=
  (∀ n : ℕ, 0 < n → T n 0 = 0) ∧
  (∀ n : ℕ, T n n = 1) ∧
  (∀ n k : ℕ, n + k % 2 = 1 → T n k = 0) ∧
  (∀ n k : ℕ, k > n → T n k = 0) ∧
  (∀ n k : ℕ, k < 0 → T n k = 0) ∧
  (∀ n k : ℕ, 2 ≤ n → 2 ≤ k →
    T n k = T (n - 2) (k - 2) + (k : ℚ) ^ 2 / 4 * T (n - 2) k)

end Audit.A3306s74
