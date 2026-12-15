import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s75

def claim_1 : Prop :=
  ∀ (T : ℕ → ℕ → ℚ) (k : ℕ) (x : ℂ),
    (∀ n : ℕ, 0 < n → T n 0 = 0) →
    (∀ n : ℕ, T n n = 1) →
    (∀ n k : ℕ, k > n → T n k = 0) →
    (∀ n k : ℕ, Odd (n + k) → T n k = 0) →
    (∀ n : ℕ, 2 ≤ n → T n 1 = (1 / 4 : ℚ) * T (n - 2) 1) →
    (∀ n k : ℕ, 2 ≤ n → 2 ≤ k →
      T n k = T (n - 2) (k - 2) + ((k : ℚ) ^ 2 / 4) * T (n - 2) k) →
    (Complex.exp (x / 2) - Complex.exp (-(x / 2))) ^ k =
      (Nat.factorial k : ℂ) *
        ∑' n : ℕ, if k ≤ n then
          (T n k : ℂ) * x ^ n / (Nat.factorial n : ℂ)
        else 0

end Audit.A3306s75
