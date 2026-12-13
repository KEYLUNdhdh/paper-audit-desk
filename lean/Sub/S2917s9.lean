import Mathlib
import Audit.A2917
import Audit.A2917s9

set_option autoImplicit false

namespace Sub.S2917s9

theorem solution : Audit.A2917.claim_9 ↔ Audit.A2917s9.claim_1 := by
  unfold Audit.A2917.claim_9 Audit.A2917s9.claim_1
  simp only [one_div]

end Sub.S2917s9
