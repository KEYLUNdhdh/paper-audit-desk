import Mathlib

set_option autoImplicit false

namespace Audit.A3306s13

def LehmerW (n : ℕ) : ℤ := 0

def claim_1 : Prop :=
  ∀ n : ℕ,
    (LehmerW (9 * n) ≡ (-1 : ℤ) ^ n [ZMOD (3 : ℤ) ^ 3]) ∧
    (LehmerW (9 * n + 3) = (-1 : ℤ) ^ (n - 1)) ∧
    (LehmerW (9 * n + 6) ≡ (-1 : ℤ) ^ (n - 1) * 8 [ZMOD (3 : ℤ) ^ 3])

end Audit.A3306s13
