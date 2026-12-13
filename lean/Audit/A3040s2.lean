import Mathlib

set_option autoImplicit false

namespace Audit.A3040s2

def claim_1 : Prop :=
  ∀ (G X : Type) [Group G] [MulAction G X] [Fintype G] [Fintype X],
    (Nat.card (Quotient (MulAction.orbitRel G X)) : ℚ) =
      (1 / (Nat.card G : ℚ)) *
        ∑ g : G, (Nat.card { x : X // g • x = x } : ℚ)

end Audit.A3040s2
