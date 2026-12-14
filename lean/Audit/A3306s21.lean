import Mathlib

set_option autoImplicit false

namespace Audit.A3306s21

def claim_1 : Prop :=
  ∀ (W : ℕ → ℤ),
    W 15 = -136085041 ∧
    W 15 ≡ 8 [ZMOD 3 ^ 3] ∧
    (∀ n : ℕ, W (9 * n + 6) ≡ -1 - 24 - 3 [ZMOD 3 ^ 3]) ∧
    (-1 - 24 - 3 : ℤ) ≡ -1 [ZMOD 3 ^ 3]

end Audit.A3306s21
