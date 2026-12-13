import Mathlib
import Audit.A3109
import Audit.A3109s5

set_option autoImplicit false

namespace Sub.S3109s5

theorem solution : Audit.A3109.claim_5 ↔ Audit.A3109s5.claim_1 := by
  constructor
  · intro h v t hv
    obtain ⟨hv0, hv1, ht0, ht1⟩ := hv
    exact h t v ht0 ht1 hv0 hv1
  · intro h t v ht0 ht1 hv0 hv1
    exact h v t ⟨hv0, hv1, ht0, ht1⟩

end Sub.S3109s5
