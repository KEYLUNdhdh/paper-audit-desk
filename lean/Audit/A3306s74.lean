import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s74

/-- The central factorial numbers T(n,k) of the second kind satisfy:
    T(n,k) = T(n-2, k-2) + (k²/4) T(n-2, k)
    with T(n,0) = 0 for n > 0, T(n,n) = 1 for n ≥ 0,
    and T(n,k) = 0 when n+k is odd, k > n, or k < 0. -/
def claim_1 : Prop :=
  ∀ (T : ℤ → ℤ → ℚ),
    (∀ n k : ℕ, T n k = T (n - 2) (k - 2) + (k ^ 2 : ℚ) / 4 * T (n - 2) k) ∧
    (∀ n : ℕ, n > 0 → T n 0 = 0) ∧
    (∀ n : ℕ, T n n = 1) ∧
    (∀ n k : ℕ, Odd (n + k) → T n k = 0) ∧
    (∀ n k : ℕ, k > n → T n k = 0) ∧
    (∀ n : ℕ, ∀ k : ℤ, k < 0 → T (n : ℤ) k = 0)

end Audit.A3306s74
