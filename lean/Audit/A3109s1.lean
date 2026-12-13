import Mathlib

set_option autoImplicit false

namespace Audit.A3109s1

noncomputable def claim_1 : Prop :=
  ∀ (t v : ℝ),
    0 < t ∧ 0 ≤ v ∧ v ≤ 1 →
      ((1 - v) + v * t) / t ^ v ≤
        Real.exp (v * (1 - v) * (t - 1) ^ 2 / t)

end Audit.A3109s1
