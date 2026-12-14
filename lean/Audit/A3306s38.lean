import Mathlib

set_option autoImplicit false

namespace Audit.A3306s38

def claim_1 : Prop :=
  ∀ n : ℕ,
    (Odd n →
      (∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * n + 2) (3 * k) : ℤ) * (-1) ^ k)
        = (-1) ^ ((n + 1) / 2) * 3 ^ ((3 * n + 1) / 2)) ∧
    (Even n →
      (∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * n + 2) (3 * k) : ℤ) * (-1) ^ k)
        = (-1) ^ (n / 2) * 3 ^ ((3 * n) / 2))

end Audit.A3306s38
