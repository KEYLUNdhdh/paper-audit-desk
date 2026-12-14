import Mathlib

set_option autoImplicit false

namespace Audit.A3306s33

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (Odd n →
      (∑ k ∈ Finset.range n, (Nat.choose (3 * n) (3 * k + 1) : ℤ) * (-1 : ℤ) ^ (k + 1)) =
        (-1 : ℤ) ^ ((n + 1) / 2) * (3 : ℤ) ^ ((3 * n - 1) / 2)) ∧
    (Even n →
      (∑ k ∈ Finset.range n, (Nat.choose (3 * n) (3 * k + 1) : ℤ) * (-1 : ℤ) ^ (k + 1)) =
        (-1 : ℤ) ^ (n / 2) * (3 : ℤ) ^ (3 * n / 2 - 1))

end Audit.A3306s33
