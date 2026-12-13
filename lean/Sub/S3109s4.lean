import Mathlib
import Audit.A3109
import Audit.A3109s4

set_option autoImplicit false

namespace Sub.S3109s4

theorem solution : Audit.A3109.claim_4 ↔ Audit.A3109s4.claim_1 := by
  constructor
  · intro h t v ht hv
    obtain ⟨ht0, ht1⟩ := ht
    obtain ⟨hv0, hv1⟩ := hv
    have h1 := h t v ht0 ht1 hv0 hv1
    have e : v * (1 - v) / 2 * (t - 1) ^ 2 = v * (1 - v) * (t - 1) ^ 2 / 2 := by ring
    rw [e]
    exact h1
  · intro h t v ht0 ht1 hv0 hv1
    have h1 := h t v ⟨ht0, ht1⟩ ⟨hv0, hv1⟩
    have e : v * (1 - v) * (t - 1) ^ 2 / 2 = v * (1 - v) / 2 * (t - 1) ^ 2 := by ring
    rw [e]
    exact h1

end Sub.S3109s4
