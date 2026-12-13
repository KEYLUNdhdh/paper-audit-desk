import Mathlib

set_option autoImplicit false

namespace Audit.A3109s5

noncomputable def m_v (v t : ℝ) : ℝ :=
  1 + (v * (1 - v) * (t - 1) ^ 2 / 2) * ((t + 1) / 2) ^ (-v - 1)

noncomputable def M_v (v t : ℝ) : ℝ :=
  1 + (v * (1 - v) * (t - 1) ^ 2 / 2) * t ^ (-v - 1)

noncomputable def claim_1 : Prop :=
  ∀ v t : ℝ,
    0 ≤ v ∧ v ≤ 1 ∧ 0 < t ∧ t ≤ 1 →
      m_v v t ≤ ((1 - v) + v * t) / t ^ v ∧
      ((1 - v) + v * t) / t ^ v ≤ M_v v t

end Audit.A3109s5
