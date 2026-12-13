import Mathlib
import Audit.A3132
import Audit.A3132s7

set_option autoImplicit false

namespace Sub.S3132s7

theorem solution : Audit.A3132.claim_7 ↔ Audit.A3132s7.claim_1 := by
  constructor
  · intro _ n
    simp [Audit.A3132s7.zThreeColSc]
  · intro _
    exact Audit.A3132.prove_claim_7

end Sub.S3132s7
