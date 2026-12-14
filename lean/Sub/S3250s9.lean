import Mathlib
import Audit.A3250
import Audit.A3250s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3250s9

theorem solution : Audit.A3250.claim_9 ↔ Audit.A3250s9.claim_1 := by
  unfold Audit.A3250.claim_9 Audit.A3250s9.claim_1 Audit.A3250s9.fccIntegrand
  exact Iff.rfl

end Sub.S3250s9
