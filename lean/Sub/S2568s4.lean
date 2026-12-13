import Mathlib
import Audit.A2568
import Audit.A2568s4

set_option autoImplicit false

namespace Sub.S2568s4

theorem solution : Audit.A2568.claim_4 ↔ Audit.A2568s4.claim_1 := by
  constructor
  · intro h
    exact h
  · intro h
    exact h

end Sub.S2568s4
