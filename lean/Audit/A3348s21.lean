import Mathlib

set_option autoImplicit false

namespace Audit.A3348s21

def claim_1 : Prop :=
  ∀ (p q k : ℕ) [hp : Fact (Nat.Prime p)] (hk : p ∣ k) (hkp : k ≠ 0),
    (q - 2 * k) * (Nat.choose (q - 1) (k - 1) : ℚ) / k -
      (q - 1) * ((q / p - 2 * k / p) / (k / p) : ℚ) * (Nat.choose (q / p - 1) (k / p - 1) : ℚ) =
    (q - 2 * k : ℚ) / k * ((Nat.choose (q - 1) (k - 1) : ℚ) -
      ((q - 1 : ℚ) * (Nat.choose (q / p - 1) (k / p - 1) : ℚ)))

end Audit.A3348s21
