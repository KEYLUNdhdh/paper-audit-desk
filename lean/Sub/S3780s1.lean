import Mathlib
import Audit.A3780
import Audit.A3780s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3780s1

theorem solution : Audit.A3780.claim_1 ↔ Audit.A3780s1.claim_1 := by
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h
    linarith
  constructor
  · intro h
    have hp := (h (p := 1) (x := 1) (by norm_num) (by norm_num)).2
    norm_num [Audit.A3780.logK2] at hp
    linarith
  · intro h
    have hp := (h (lam := 1) (x := 1) (by norm_num) (by norm_num)).2
    norm_num at hp
    linarith

end Sub.S3780s1
