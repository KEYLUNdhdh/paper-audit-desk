import Mathlib
import Audit.A3307
import Audit.A3307s71

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s71

set_option maxHeartbeats 30000 in
theorem solution : Audit.A3307.claim_71 ↔ Audit.A3307s71.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A3307.claim_71, Audit.A3307s71.claim_1]; rfl)
  | (simp only [Audit.A3307.claim_71, Audit.A3307s71.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A3307.claim_71, Audit.A3307s71.claim_1, Audit.A3307s71.rightShiftSet, Audit.A3307s71.leftShiftSet, Audit.A3307s71.ultraRightShiftSet]; rfl)
  | (simp only [Audit.A3307.claim_71, Audit.A3307s71.claim_1, Audit.A3307s71.rightShiftSet, Audit.A3307s71.leftShiftSet, Audit.A3307s71.ultraRightShiftSet]; first | rfl | tauto)
  | (simp [Audit.A3307.claim_71, Audit.A3307s71.claim_1, Audit.A3307s71.rightShiftSet, Audit.A3307s71.leftShiftSet, Audit.A3307s71.ultraRightShiftSet]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S3307s71
