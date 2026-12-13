import Mathlib
import Audit.A2583
import Audit.A2583s4

set_option autoImplicit false

namespace Sub.S2583s4

theorem solution : Audit.A2583.claim_4 ↔ Audit.A2583s4.claim_1 := by
  constructor
  · intro _ q _ F _ _ _ n hn
    exact (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn F).symm
  · intro _ K _ _ n hn
    exact (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < n) K).symm

end Sub.S2583s4
