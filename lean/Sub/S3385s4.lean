import Mathlib
import Audit.A3385
import Audit.A3385s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3385s4

theorem solution : Audit.A3385.claim_4 ↔ Audit.A3385s4.claim_1 := by
  exact Iff.rfl

end Sub.S3385s4
