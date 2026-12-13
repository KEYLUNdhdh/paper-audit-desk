import Mathlib
import Audit.A3109
import Audit.A3109s10

set_option autoImplicit false

namespace Sub.S3109s10

theorem solution : Audit.A3109.claim_10 ↔ Audit.A3109s10.claim_1 := by
  constructor
  · intro h t v r ht
    obtain ⟨ht1, hv0, hv1, hr0, hr1⟩ := ht
    exact h t v r ht1 hv0 hv1 hr0 hr1
  · intro h t v r ht1 hv0 hv1 hr0 hr1
    exact h t v r ⟨ht1, hv0, hv1, hr0, hr1⟩

end Sub.S3109s10
