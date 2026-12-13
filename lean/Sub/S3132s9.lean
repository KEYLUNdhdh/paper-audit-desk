import Mathlib
import Audit.A3132
import Audit.A3132s9

set_option autoImplicit false

namespace Sub.S3132s9

theorem solution : Audit.A3132.claim_9 ↔ Audit.A3132s9.claim_1 := by
  constructor
  · intro _
    intro n
    rfl
  · intro _
    exact Audit.A3132.prove_claim_9

end Sub.S3132s9
