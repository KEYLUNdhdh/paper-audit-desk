import Mathlib

set_option autoImplicit false

namespace Audit.A3306s19

def LehmerW (n : ℕ) : ℤ := 0

def claim_1 : Prop :=
  ∀ n n₀ : ℕ, n₀ ≤ n →
    (Odd n₀ → LehmerW (9 * n + 6) ≡ (-1 : ℤ) ^ (n - 1) * 8 [ZMOD (3 : ℤ) ^ ((3 * n₀ + 1) / 2)]) ∧
    (Even n₀ → LehmerW (9 * n + 6) ≡ (-1 : ℤ) ^ (n - 1) * 8 [ZMOD (3 : ℤ) ^ ((3 * n₀) / 2)])

end Audit.A3306s19
