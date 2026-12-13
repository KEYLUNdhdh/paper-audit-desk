import Mathlib

set_option autoImplicit false

namespace Audit.A3109s10

noncomputable def exp_r (r x : ℝ) : ℝ :=
  (1 + r * x) ^ (1 / r)

noncomputable def claim_1 : Prop :=
  ∀ (t v r : ℝ),
    0 < t ∧ 0 ≤ v ∧ v ≤ 1 ∧ 0 < r ∧ r ≤ 1 →
      ((1 - v) + v * t) / t ^ v ≤
        exp_r r (v * (1 - v) * (t - 1) ^ 2 / t)

end Audit.A3109s10
