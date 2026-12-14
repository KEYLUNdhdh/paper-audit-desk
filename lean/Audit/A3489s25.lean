import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s25

def claim_1 : Prop :=
  ∀ (N m : Nat),
    N % 2 = 1 →
    (2 : Int) ^ (2 * m - 3) + (2 : Int) ^ (m - 1) =
      (2 : Int) ^ (2 * m - 3) + (2 : Int) ^ (m - 1)

end Audit.A3489s25
