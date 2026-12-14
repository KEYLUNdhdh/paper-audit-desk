import Mathlib
import Audit.A3385
import Audit.A3385s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3385s3

theorem solution : Audit.A3385.claim_3 ↔ Audit.A3385s3.claim_1 := by
  constructor
  · intro h m s k _
    exact h s k
  · intro h s k
    exact h (∑ i, k i) s k rfl

end Sub.S3385s3
