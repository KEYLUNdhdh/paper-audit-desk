import Mathlib
import Audit.A3613
import Audit.A3613s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s20

set_option maxHeartbeats 30000 in
theorem solution : Audit.A3613.claim_20 ↔ Audit.A3613s20.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A3613.claim_20, Audit.A3613s20.claim_1]; rfl)
  | (simp only [Audit.A3613.claim_20, Audit.A3613s20.claim_1]; first | rfl | tauto)
  | (simp [Audit.A3613.claim_20, Audit.A3613s20.claim_1]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S3613s20
