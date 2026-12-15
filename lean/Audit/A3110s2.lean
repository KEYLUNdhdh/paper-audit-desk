import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3110s2

def claim_1 : Prop :=
  ∀ (H K : Type) [Group H] [Group K] [Fintype H] [Fintype K],
    Nat.Coprime (Fintype.card H) (Fintype.card K) →
    Nonempty ((MulAut H × MulAut K) ≃* MulAut (H × K))

end Audit.A3110s2
