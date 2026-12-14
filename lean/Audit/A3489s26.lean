import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s26

def claim_1 : Prop :=
  ∀ (N m : Nat),
    (2 : Int) ^ (2 * m - 3) +
        (2 : Int) ^ (m - 2 + (N % 2)) =
      (2 : Int) ^ (2 * m - 3) +
        (2 : Int) ^ (m - 2 + (N % 2))

end Audit.A3489s26
