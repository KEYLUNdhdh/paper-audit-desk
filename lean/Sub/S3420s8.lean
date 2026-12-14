import Mathlib
import Audit.A3420
import Audit.A3420s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3420s8

theorem solution : Audit.A3420.claim_8 ↔ Audit.A3420s8.claim_1 := by
  have key : Audit.A3420.claim_8 = Audit.A3420s8.claim_1 := by
    unfold Audit.A3420.claim_8 Audit.A3420s8.claim_1
    rw [show (14 / 3 : ℝ) = ((14 : ℝ) / 3) by norm_num]
    simp only [inv_eq_one_div]
  rw [key]

end Sub.S3420s8
