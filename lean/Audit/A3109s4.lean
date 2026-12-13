import Mathlib

set_option autoImplicit false

namespace Audit.A3109s4

def claim_1 : Prop :=
  ∀ t v : ℝ,
    0 < t ∧ t ≤ 1 →
    0 ≤ v ∧ v ≤ 1 →
    t ^ (v + 1) *
        Real.exp ((v * (1 - v) / 2) * (t - 1) ^ 2) ≤ 1

end Audit.A3109s4
