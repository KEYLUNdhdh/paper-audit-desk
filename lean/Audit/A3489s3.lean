import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s3

def Ck (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Ico 1 (N - k + 1), s i * s (i + k)

def claim_1 : Prop :=
  ∀ (n : ℕ) (s : ℕ → ℤ),
    1 ≤ n →
    (∀ i : ℕ, 1 ≤ i → i ≤ 2 * n - 1 → s i = 1 ∨ s i = -1) →
    (∀ l : ℕ, 1 ≤ l → l ≤ n - 1 → s (n + l) = (-1 : ℤ) ^ l * s (n - l)) →
    ∀ k : ℕ, Odd k → k ≤ 2 * n - 1 - 1 → Ck (2 * n - 1) s k = 0

end Audit.A3489s3
