import Mathlib
import Audit.A3109
import Audit.A3109s8

set_option autoImplicit false

namespace Sub.S3109s8

theorem solution : Audit.A3109.claim_8 ↔ Audit.A3109s8.claim_1 := by
  constructor
  · intro h t v ht hv
    obtain ⟨hv0, hv1⟩ := hv
    exact h t v ht hv0 hv1
  · intro h t v ht0 hv0 hv1
    exact h t v ht0 ⟨hv0, hv1⟩

end Sub.S3109s8
