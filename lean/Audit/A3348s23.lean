import Mathlib

set_option autoImplicit false

namespace Audit.A3348s23

def claim_1 : Prop :=
  ∀ (p q k : ℕ) [hp : Fact (Nat.Prime p)] (hpq : p < q)
    (hk : k ≤ (q - 1) / 2) (hk1 : k ≥ 1) (hpk : p ∣ k),
    (Nat.choose (q - 1) (k - 1) : ℚ) ≥ ((q - 1 : ℚ) * (Nat.choose (q / p - 1) (k / p - 1) : ℚ)) →
    (Nat.choose (q - q / p) (k - k / p) : ℚ) ≥ ((q - 1 : ℚ)) ∧
    (Nat.choose (q - q / p) (k - k / p) : ℚ) ≥ (Nat.choose (q / 2) 2 : ℚ)

end Audit.A3348s23
