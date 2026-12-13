import Mathlib
import Audit.A3040
import Audit.A3040s9

set_option autoImplicit false

namespace Sub.S3040s9

theorem solution : Audit.A3040.claim_9 ↔ Audit.A3040s9.claim_1 := by
  constructor
  · intro _
    intro n
    rfl
  · intro _
    exact Audit.A3040.prove_claim_9

end Sub.S3040s9
