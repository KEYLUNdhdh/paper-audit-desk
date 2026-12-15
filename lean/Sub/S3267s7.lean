import Mathlib
import Audit.A3267
import Audit.A3267s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3267s7

theorem solution : Audit.A3267.claim_7 ↔ Audit.A3267s7.claim_1 := by
  constructor
  · intro _ n _hn m _hm _ht i j
    simp [Audit.A3267s7.epsilonAction]
  · intro _ N m _hm i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [Audit.A3267.epsMat, hi, hj] <;> ring

end Sub.S3267s7
