import Mathlib
import Audit.A2678
import Audit.A2678s4

set_option autoImplicit false

namespace Sub.S2678s4

theorem solution : Audit.A2678.claim_4 ↔ Audit.A2678s4.claim_1 := by
  constructor
  · intro h k n A B
    exact h k n A B
  · intro h k n A B
    exact h k n A B

end Sub.S2678s4
