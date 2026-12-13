import Mathlib

set_option autoImplicit false

namespace Audit.A3109s11

noncomputable def claim_1 : Prop :=
  ∀ (t v : ℝ),
    0 < t ∧ 0 ≤ v ∧ v ≤ 1 →
      ((0 < t ∧ t ≤ 1 ∧
          (1 / (1 - (v * (1 - v) / 2) * (t - 1) ^ 2) ≤
            ((1 - v) + v * t) / t ^ v ∧
            ((1 - v) + v * t) / t ^ v ≤
              1 + (v * (1 - v) / 2) * (1 / t - 1) ^ 2)) ∨
       (1 ≤ t ∧
          (1 / (1 - (v * (1 - v) / 2) * (1 / t - 1) ^ 2) ≤
            ((1 - v) + v * t) / t ^ v ∧
            ((1 - v) + v * t) / t ^ v ≤
              1 + (v * (1 - v) / 2) * (t - 1) ^ 2)))

end Audit.A3109s11
