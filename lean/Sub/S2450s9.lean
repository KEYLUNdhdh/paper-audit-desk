import Mathlib
import Audit.A2450
import Audit.A2450s9

set_option autoImplicit false

namespace Sub.S2450s9

theorem solution : Audit.A2450.claim_9 ↔ Audit.A2450s9.claim_1 := by
  constructor
  · intro h x hx
    simpa [Real.logb, mul_div_assoc] using h x hx
  · intro h x hx
    simpa [Real.logb, mul_div_assoc] using h x hx

end Sub.S2450s9
