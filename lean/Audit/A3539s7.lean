import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3539s7

def claim_1 : Prop :=
  ∀ m1 m2 : ℕ, 2 ≤ m1 → 2 ≤ m2 → Nat.Coprime m1 m2 →
    ∀ a : ℕ, 0 < a → Nat.Coprime m1 a → Nat.Coprime m2 a →
      orderOf (a : ZMod (m1 * m2)) =
        Nat.lcm (orderOf (a : ZMod m1)) (orderOf (a : ZMod m2))

end Audit.A3539s7
