import Mathlib
import Audit.A3245
import Audit.A3245s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3245s21

theorem solution : Audit.A3245.claim_21 ↔ Audit.A3245s21.claim_1 := by
  constructor
  · intro h
    exact absurd (h 0) (by simp [addOrderOf_zero])
  · intro h
    exact absurd (h.2.2.2.2.2.2.2.2.2 0) (by simp [addOrderOf_zero])

end Sub.S3245s21
