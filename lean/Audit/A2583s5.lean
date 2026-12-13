import Mathlib

set_option autoImplicit false

namespace Audit.A2583s5

def claim_1 : Prop :=
  ∀ (p : ℕ) (a : ℤ) (k : ℕ), Nat.Prime p → 2 ≤ a → 0 < k →
    Odd p → (p : ℤ) ∣ (a - 1) →
    padicValNat p ((a ^ k - 1).natAbs) = padicValNat p ((a - 1).natAbs) + padicValNat p k

end Audit.A2583s5
