import Mathlib

set_option autoImplicit false

namespace Audit.A3306s30

def claim_1 : Prop :=
  (∀ n : ℕ, 0 < n → Odd n →
    ∑ k ∈ Finset.range (n + 1), ((Nat.choose (3 * n) (3 * k) : ℤ)) * ((-1 : ℤ) ^ k) = 0) ∧
  (∀ n' : ℕ, 0 < n' →
    (∑ k ∈ Finset.range (2 * n' + 1), ((Nat.choose (3 * (2 * n')) (3 * k) : ℤ)) * ((-1 : ℤ) ^ k)
      = 2 * ((-1 : ℤ) ^ n') * (3 : ℤ) ^ (3 * n' - 1)) ∧
    (∑ k ∈ Finset.range (2 * n' + 1), ((Nat.choose (3 * (2 * n')) (3 * k) : ℤ)) * ((-1 : ℤ) ^ k) ≡ 0 [ZMOD 9]))

end Audit.A3306s30
