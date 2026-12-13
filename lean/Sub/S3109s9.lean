import Mathlib
import Audit.A3109
import Audit.A3109s9

set_option autoImplicit false

namespace Sub.S3109s9

theorem solution : Audit.A3109.claim_9 ↔ Audit.A3109s9.claim_1 := by
  constructor
  · intro h x hx r₁ r₂ hr
    obtain ⟨hr1, hr12, hr2⟩ := hr
    exact h x r₁ r₂ hx hr1 hr12 hr2
  · intro h x r₁ r₂ hx hr1 hr12 hr2
    exact h x hx r₁ r₂ ⟨hr1, hr12, hr2⟩

end Sub.S3109s9
