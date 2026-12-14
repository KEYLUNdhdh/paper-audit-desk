import Mathlib

set_option autoImplicit false

namespace Audit.A3348s7

def claim_1 : Prop :=
  ∀ (d : Nat → Int) (p q : Nat),
    Nat.Prime p →
    (∃ m : Nat, m ≥ 1 ∧ q = p ^ m) →
    d 0 = -1 ∧
    d 1 = 1 ∧
    (∀ k : Nat, 2 ≤ k → k ≤ q - 1 → p ∣ k → d k = (q - k) * d (k - 1)) ∧
    (∀ k : Nat, 2 ≤ k → k ≤ q - 1 → ¬ p ∣ k → d k = -(k : Int) * d (k - 1))

end Audit.A3348s7
