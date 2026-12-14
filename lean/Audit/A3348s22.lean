import Mathlib

set_option autoImplicit false

namespace Audit.A3348s22

def claim_1 : Prop :=
  ∀ (p q k : ℕ) [hp : Fact (Nat.Prime p)] (hpk : ¬(p ∣ k))
    (hk2 : k ≤ (q - 1) / 2) (hk1 : k ≥ 1),
    (Nat.choose (q - 1) k : ℚ) -
      (Nat.choose (q - 1) (k - 1) : ℚ) -
      ((q - 1 : ℚ) * ((Nat.choose (q / p - 1) (k / p) : ℚ) -
        (Nat.choose (q / p - 1) ((k - 1) / p) : ℚ))) > 0

end Audit.A3348s22
