import Mathlib
import Audit.A2678
import Audit.A2678s15

set_option autoImplicit false

namespace Sub.S2678s15

theorem solution : Audit.A2678.claim_15 ↔ Audit.A2678s15.claim_1 := by
  constructor
  · intro h n A B hA
    exact (h n A B hA).deriv
  · intro _
    exact Audit.A2678.prove_claim_15

end Sub.S2678s15
