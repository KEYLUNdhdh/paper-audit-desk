import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s78

def claim_1 : Prop :=
  ∀ (t : ℕ → ℕ → ℚ) (k : ℕ) (x : ℂ),
    (∀ n : ℕ, 0 < n → t n 0 = 0) →
    (∀ n : ℕ, t n n = 1) →
    (∀ n k : ℕ, k > n → t n k = 0) →
    (∀ n k : ℕ, Odd (n + k) → t n k = 0) →
    (∀ n : ℕ, 2 ≤ n →
      t n 1 = -(((n - 2 : ℕ) : ℚ) ^ 2 / 4) * t (n - 2) 1) →
    (∀ n k : ℕ, 2 ≤ n → 2 ≤ k →
      t n k = t (n - 2) (k - 2) -
        (((n - 2 : ℕ) : ℚ) ^ 2 / 4) * t (n - 2) k) →
    (2 * Complex.log (x / 2 + Complex.sqrt (x ^ 2 / 4 + 1))) ^ k =
      (Nat.factorial k : ℂ) *
        ∑' n : ℕ, if k ≤ n then
          (t n k : ℂ) * x ^ n / (Nat.factorial n : ℂ)
        else 0

end Audit.A3306s78
