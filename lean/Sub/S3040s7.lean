import Mathlib
import Audit.A3040
import Audit.A3040s7

set_option autoImplicit false

namespace Sub.S3040s7

theorem solution : Audit.A3040.claim_7 ↔ Audit.A3040s7.claim_1 := by
  constructor
  · intro _ n
    simp [Audit.A3040s7.zThreeColSc]
  · intro _
    exact Audit.A3040.prove_claim_7

end Sub.S3040s7
