import Mathlib
import Audit.A3008
import Audit.A3008s9

set_option autoImplicit false

namespace Sub.S3008s9

theorem solution : Audit.A3008.claim_9 ↔ Audit.A3008s9.claim_1 := by
  exact Iff.rfl

end Sub.S3008s9
