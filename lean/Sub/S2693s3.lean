import Mathlib
import Audit.A2693
import Audit.A2693s3

set_option autoImplicit false

namespace Sub.S2693s3

theorem solution : Audit.A2693.claim_3 ↔ Audit.A2693s3.claim_1 := by
  constructor
  · intro h k a b c d h1 h2
    simp [Audit.A2693s3.sizeFormula]
    exact h a b c d k h1 h2
  · intro h a b c d k h1 h2
    have := h k a b c d h1 h2
    simp [Audit.A2693s3.sizeFormula] at this
    exact this

end Sub.S2693s3
