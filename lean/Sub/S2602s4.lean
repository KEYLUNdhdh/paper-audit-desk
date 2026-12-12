import Mathlib
import Audit.A2602
import Audit.A2602s4

set_option autoImplicit false

namespace Sub.S2602s4

theorem solution : Audit.A2602.claim_4 ↔ Audit.A2602s4.claim_1 := by
  constructor
  · intro _
    unfold Audit.A2602s4.claim_1 Audit.A2602s4.associatedSeq
    decide
  · intro _
    exact Audit.A2602.prove_claim_4

end Sub.S2602s4
