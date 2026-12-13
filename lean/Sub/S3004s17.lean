import Mathlib
import Audit.A3004
import Audit.A3004s17

set_option autoImplicit false

namespace Sub.S3004s17

theorem solution : Audit.A3004.claim_17 ↔ Audit.A3004s17.claim_1 := by
  constructor <;> intro h R _ K L U <;> have hh := h R K L U <;>
    simpa [Audit.A3004.ordProd] using hh

end Sub.S3004s17
