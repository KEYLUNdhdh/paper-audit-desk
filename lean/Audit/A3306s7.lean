import Mathlib

set_option autoImplicit false

namespace Audit.A3306s7

def per4 : ℕ → ℤ :=
  fun n =>
    if n = 0 then 1
    else List.getD [80, 19, 26, 28, 62, 28, 26, 19, 80, 1, 62, 55, 53, 19, 53, 55, 62, 1] ((n - 1) % 18) 0
def claim_1 : Prop :=
  ∀ (W : ℕ → ℤ),
    (∀ n : ℕ, W (3 * n) ≡ per4 n [ZMOD 3 ^ 4]) ∧
    (∀ n : ℕ, W (3 * (n + 19)) ≡ W (3 * (n + 1)) [ZMOD 3 ^ 4])

end Audit.A3306s7
