import Mathlib

set_option autoImplicit false

namespace Audit.A3109s3

noncomputable def claim_1 : Prop :=
  ∀ (t v : ℝ),
    0 < t ∧ 0 ≤ v ∧ v ≤ 1 →
      ((0 < t ∧ t ≤ 1 ∧
          Real.exp (v * (1 - v) / 2 * (t - 1) ^ 2) ≤
            ((1 - v) + v * t) / t ^ v ∧
            ((1 - v) + v * t) / t ^ v ≤
              Real.exp (v * (1 - v) / 2 * (1 / t - 1) ^ 2)) ∨
       (1 ≤ t ∧
          Real.exp (v * (1 - v) / 2 * (1 / t - 1) ^ 2) ≤
            ((1 - v) + v * t) / t ^ v ∧
            ((1 - v) + v * t) / t ^ v ≤
              Real.exp (v * (1 - v) / 2 * (t - 1) ^ 2)))

end Audit.A3109s3
