import Mathlib
import Audit.A3109
import Audit.A3109s6

set_option autoImplicit false

namespace Sub.S3109s6

theorem solution : Audit.A3109.claim_6 ↔ Audit.A3109s6.claim_1 := by
  constructor
  · intro h v t hv
    obtain ⟨hv0, hv1, ht0, ht1⟩ := hv
    obtain ⟨h1, h2⟩ := h t v ht0 ht1 hv0 hv1
    constructor
    · calc Audit.A3109s6.M_v v t = 1 + v * (1 - v) * (t - 1) ^ 2 / 2 * t ^ (-v - 1) := by
            unfold Audit.A3109s6.M_v
            ring
        _ ≤ Real.exp (v * (1 - v) * (1 / t - 1) ^ 2 / 2) := h1
        _ = Real.exp ((v * (1 - v) / 2) * (1 / t - 1) ^ 2) := by
            congr 1
            ring
    · calc Real.exp ((v * (1 - v) / 2) * (t - 1) ^ 2) = Real.exp (v * (1 - v) * (t - 1) ^ 2 / 2) := by
            congr 1
            ring
        _ ≤ 1 + v * (1 - v) * (t - 1) ^ 2 / 2 * ((t + 1) / 2) ^ (-v - 1) := h2
        _ = Audit.A3109s6.m_v v t := by
            unfold Audit.A3109s6.m_v
            ring
  · intro h t v ht0 ht1 hv0 hv1
    obtain ⟨h1, h2⟩ := h v t ⟨hv0, hv1, ht0, ht1⟩
    constructor
    · calc 1 + v * (1 - v) * (t - 1) ^ 2 / 2 * t ^ (-v - 1) = Audit.A3109s6.M_v v t := by
            unfold Audit.A3109s6.M_v
            ring
        _ ≤ Real.exp ((v * (1 - v) / 2) * (1 / t - 1) ^ 2) := h1
        _ = Real.exp (v * (1 - v) * (1 / t - 1) ^ 2 / 2) := by
            congr 1
            ring
    · calc Real.exp (v * (1 - v) * (t - 1) ^ 2 / 2) = Real.exp ((v * (1 - v) / 2) * (t - 1) ^ 2) := by
            congr 1
            ring
        _ ≤ Audit.A3109s6.m_v v t := h2
        _ = 1 + v * (1 - v) * (t - 1) ^ 2 / 2 * ((t + 1) / 2) ^ (-v - 1) := by
            unfold Audit.A3109s6.m_v
            ring

end Sub.S3109s6
