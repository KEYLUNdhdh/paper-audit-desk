import Mathlib

set_option autoImplicit false

namespace Audit.A3306s17

def claim_1 : Prop :=
  ∀ (W : ℕ → ℤ) (n₀ n : ℕ), n₀ ≤ n →
    if Odd n₀ then
      W (9 * n) ≡ (-1 : ℤ) ^ n [ZMOD 3 ^ ((3 * n₀ - 1) / 2)]
    else
      W (9 * n) ≡ (-1 : ℤ) ^ n [ZMOD 3 ^ ((3 * n₀) / 2 - 1)]

end Audit.A3306s17
