import Mathlib

set_option autoImplicit false

namespace Audit.A3109s13

noncomputable def exp_r (r x : ℝ) : ℝ :=
  (1 + r * x) ^ (1 / r)

noncomputable def claim_1 : Prop :=
  ∀ (t v r₁ r₂ : ℝ),
    0 < t ∧ 0 ≤ v ∧ v ≤ 1 ∧
    -1 ≤ r₁ ∧ r₁ < 0 ∧ 0 < r₂ ∧ r₂ ≤ 1 →
      ((0 < t ∧ t ≤ 1 ∧
          0 ≤ 1 + r₁ * (v * (1 - v) / 2 * (t - 1) ^ 2) ∧
          0 ≤ 1 + r₂ * (v * (1 - v) / 2 * (1 / t - 1) ^ 2) ∧
          exp_r r₁ (v * (1 - v) / 2 * (t - 1) ^ 2) ≤
            ((1 - v) + v * t) / t ^ v ∧
            ((1 - v) + v * t) / t ^ v ≤
              exp_r r₂ (v * (1 - v) / 2 * (1 / t - 1) ^ 2)) ∨
       (1 ≤ t ∧
          0 ≤ 1 + r₁ * (v * (1 - v) / 2 * (1 / t - 1) ^ 2) ∧
          0 ≤ 1 + r₂ * (v * (1 - v) / 2 * (t - 1) ^ 2) ∧
          exp_r r₁ (v * (1 - v) / 2 * (1 / t - 1) ^ 2) ≤
            ((1 - v) + v * t) / t ^ v ∧
            ((1 - v) + v * t) / t ^ v ≤
              exp_r r₂ (v * (1 - v) / 2 * (t - 1) ^ 2)))

end Audit.A3109s13
