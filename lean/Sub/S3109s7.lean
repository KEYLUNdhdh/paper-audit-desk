import Mathlib
import Audit.A3109
import Audit.A3109s7

set_option autoImplicit false

namespace Sub.S3109s7

theorem solution : Audit.A3109.claim_7 ↔ Audit.A3109s7.claim_1 := by
  constructor
  · intro h v hv
    obtain ⟨hv0, hv1⟩ := hv
    exact h v hv0 hv1
  · intro h v hv0 hv1
    exact h v ⟨hv0, hv1⟩

end Sub.S3109s7
