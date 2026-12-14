import Mathlib
import Audit.A3770
import Audit.A3770s34

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3770s34

set_option maxHeartbeats 30000 in
theorem solution : Audit.A3770.claim_34 ↔ Audit.A3770s34.claim_1 := by
  first
  | rfl
  | exact Iff.rfl
  | (dsimp only [Audit.A3770.claim_34, Audit.A3770s34.claim_1]; rfl)
  | (simp only [Audit.A3770.claim_34, Audit.A3770s34.claim_1]; first | rfl | tauto)
  | (dsimp only [Audit.A3770.claim_34, Audit.A3770s34.claim_1, Audit.A3770.loLast]; rfl)
  | (simp only [Audit.A3770.claim_34, Audit.A3770s34.claim_1, Audit.A3770.loLast]; first | rfl | tauto)
  | (simp [Audit.A3770.claim_34, Audit.A3770s34.claim_1, Audit.A3770.loLast]; first | rfl | tauto | omega | linarith | norm_num | ring)

end Sub.S3770s34
