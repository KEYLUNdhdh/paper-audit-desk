import Mathlib

set_option autoImplicit false

namespace Audit.A3109s2

noncomputable def claim_1 : Prop :=
  ∀ (t v : ℝ),
    0 < t ∧ 0 ≤ v ∧ v ≤ 1 →
      t ^ (v - 1) * (t + 1) *
          Real.exp (v * (1 - v) * (t - 1) ^ 2 / t) ≥ 1

end Audit.A3109s2
