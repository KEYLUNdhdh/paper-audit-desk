import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s105

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    (∑ a : F, a) = (∑ a : {x : F // x ≠ 0}, (a : F)) ∧
    (∑ a : {x : F // x ≠ 0}, (a : F)) = 0

end Audit.A3348s105
