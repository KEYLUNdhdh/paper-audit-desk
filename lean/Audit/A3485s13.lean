import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s13

def claim_1 : Prop :=
  ∀ (n : Nat) (χ : Nat → Complex),
    1 ≤ n →
    (∀ a : Nat, Nat.gcd a n > 1 → χ a = 0) →
    (∀ a : Nat, 1 ≤ a → a ≤ n →
      χ a = 0 ↔ Nat.gcd a n > 1 ∨ Nat.gcd a n = 1)

end Audit.A3485s13
