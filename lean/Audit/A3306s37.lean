import Mathlib

set_option autoImplicit false

namespace Audit.A3306s37

def claim_1 : Prop := ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * n + 1) (3 * k + 2) : ℤ) * (-1 : ℤ) ^ k) = if Odd n then (-1 : ℤ) ^ ((n + 1) / 2) * 16 * 3 ^ ((3 * n - 1) / 2) else 0

end Audit.A3306s37
