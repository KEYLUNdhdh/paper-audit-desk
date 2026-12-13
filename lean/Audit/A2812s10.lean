import Mathlib

set_option autoImplicit false

namespace Audit.A2812s10

def denumerant2 (n a b : Nat) : Nat :=
  ∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
    if x.val * a + y.val * b = n then 1 else 0

def sWeighted (lambda : Complex) (p a b : Nat) : Complex :=
  ∑ n ∈ Finset.range (p * a * b + 1),
    if denumerant2 n a b ≤ p then lambda ^ n * (n : Complex) else 0

def claim_1 : Prop :=
  ∀ (a b p : Nat) (lambda : Complex),
    0 < a → 0 < b → Nat.gcd a b = 1 →
    lambda ≠ 1 → lambda ^ b = 1 →
    sWeighted lambda p a b =
      (a * b * ((2 * p + 1) * a - 1)) / (2 * (lambda ^ a - 1))
      - (a ^ 2 * lambda ^ a) / (lambda ^ a - 1) ^ 2
      + lambda / (lambda - 1) ^ 2 ∧
  ∀ (zeta : Complex),
    zeta ^ 5 = 1 → zeta ≠ 1 →
      sWeighted zeta 0 7 5 =
        34 * zeta + 2 * zeta ^ 2 + 65 * zeta ^ 3 + 13 * zeta ^ 4 ∧
      sWeighted zeta 1 7 5 =
        286 * zeta + 156 * zeta ^ 2 + 366 * zeta ^ 3 + 216 * zeta ^ 4 + 105 ∧
      sWeighted zeta 2 7 5 =
        784 * zeta + 555 * zeta ^ 2 + 912 * zeta ^ 3 + 664 * zeta ^ 4 + 455 ∧
      sWeighted zeta 3 7 5 =
        1525 * zeta + 1199 * zeta ^ 2 + 1703 * zeta ^ 3 + 1357 * zeta ^ 4 + 1050 ∧
      sWeighted zeta 4 7 5 =
        2512 * zeta + 2088 * zeta ^ 2 + 2739 * zeta ^ 3 + 2295 * zeta ^ 4 + 1890 ∧
      sWeighted zeta 5 7 5 =
        3744 * zeta + 3222 * zeta ^ 2 + 4020 * zeta ^ 3 + 3478 * zeta ^ 4 + 2975

end Audit.A2812s10
