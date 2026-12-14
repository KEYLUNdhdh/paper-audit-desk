import Mathlib
import Audit.A3348
import Audit.A3348s62

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s62

set_option maxHeartbeats 30000 in
theorem solution : Audit.A3348.claim_62 ↔ Audit.A3348s62.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A3348.claim_62, Audit.A3348s62.claim_1]; rfl)
  | (simp only [Audit.A3348.claim_62, Audit.A3348s62.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A3348.claim_62, Audit.A3348s62.claim_1, Audit.A3348.rTermS, Audit.A3348.iterRS, Audit.A3348.rcS, Audit.A3348s62.R1, Audit.A3348s62.Rc]; rfl)
  | (simp only [Audit.A3348.claim_62, Audit.A3348s62.claim_1, Audit.A3348.rTermS, Audit.A3348.iterRS, Audit.A3348.rcS, Audit.A3348s62.R1, Audit.A3348s62.Rc]; first | rfl | tauto)
  | (simp [Audit.A3348.claim_62, Audit.A3348s62.claim_1, Audit.A3348.rTermS, Audit.A3348.iterRS, Audit.A3348.rcS, Audit.A3348s62.R1, Audit.A3348s62.Rc]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S3348s62
