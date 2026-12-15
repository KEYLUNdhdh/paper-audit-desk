import Mathlib
import Audit.A3266
import Audit.A3266s41

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3266s41

theorem solution : Audit.A3266.claim_41 ↔ Audit.A3266s41.claim_1 := by
  unfold Audit.A3266.claim_41 Audit.A3266s41.claim_1
  rfl

end Sub.S3266s41
