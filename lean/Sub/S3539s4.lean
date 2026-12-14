import Mathlib
import Audit.A3539
import Audit.A3539s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3539s4

theorem solution : Audit.A3539.claim_4 ↔ Audit.A3539s4.claim_1 := by
  constructor
  · intro _ q _ F _ _ _ n hn
    exact (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn F).symm
  · intro _ K _ _ n hn
    exact (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < n) K).symm

end Sub.S3539s4
