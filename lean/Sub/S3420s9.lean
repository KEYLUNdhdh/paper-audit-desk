import Mathlib
import Audit.A3420
import Audit.A3420s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3420s9

theorem solution : Audit.A3420.claim_9 ↔ Audit.A3420s9.claim_1 := by
  unfold Audit.A3420.claim_9 Audit.A3420s9.claim_1 Audit.A3420s9.fccIntegrand
  exact Iff.rfl

end Sub.S3420s9
