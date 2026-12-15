import Mathlib
import Audit.A3348
import Audit.A3348s65

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s65

theorem solution : Audit.A3348.claim_65 ↔ Audit.A3348s65.claim_1 := by
  constructor
  · intro _
    unfold Audit.A3348s65.claim_1 Audit.A3348s65.averageNumber
    norm_num [Nat.choose, abs_lt]
  · intro _
    unfold Audit.A3348.claim_65
    norm_num [Nat.choose, abs_lt]

end Sub.S3348s65
