import Mathlib

set_option autoImplicit false

namespace Audit.A3306s34

def claim_1 : Prop := ∀ n : ℕ, 1 ≤ n →
  8 * ∑ k ∈ Finset.range n, (-(((-1 : ℤ)^k))) * ((3 * n).choose (3 * k + 2) : ℤ)
    = if n % 2 = 1 then
        ((-1 : ℤ)^((n + 1) / 2)) * 8 * (3 : ℤ)^((3 * n - 1) / 2)
      else
        ((-1 : ℤ)^(n / 2)) * 8 * (3 : ℤ)^(3 * n / 2 - 1)

end Audit.A3306s34
