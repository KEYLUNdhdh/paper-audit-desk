import Mathlib
import Audit.A3348
import Audit.A3348s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s36

theorem solution : Audit.A3348.claim_36 ↔ Audit.A3348s36.claim_1 := by
  constructor
  · intro h n k
    exact h n k
  · intro h n k
    exact h n k

end Sub.S3348s36
