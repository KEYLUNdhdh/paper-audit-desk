import Mathlib
import Audit.A3267
import Audit.A3267s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3267s6

set_option maxHeartbeats 30000 in
theorem solution : Audit.A3267.claim_6 ↔ Audit.A3267s6.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A3267.claim_6, Audit.A3267s6.claim_1]; rfl)
  | (simp only [Audit.A3267.claim_6, Audit.A3267s6.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A3267.claim_6, Audit.A3267s6.claim_1, Audit.A3267s6.massExpressionN7, Audit.A3267s6.chiSL7]; rfl)
  | (simp only [Audit.A3267.claim_6, Audit.A3267s6.claim_1, Audit.A3267s6.massExpressionN7, Audit.A3267s6.chiSL7]; first | rfl | tauto)
  | (simp [Audit.A3267.claim_6, Audit.A3267s6.claim_1, Audit.A3267s6.massExpressionN7, Audit.A3267s6.chiSL7]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S3267s6
