import Mathlib

set_option autoImplicit false

namespace Audit.A3109s8

def claim_1 : Prop :=
  ∀ t v : ℝ,
    t > 0 →
    0 ≤ v ∧ v ≤ 1 →
    ((1 - v) + v * t) / t ^ v ≤
      1 + v * (1 - v) * (t - 1) ^ 2 / t

end Audit.A3109s8
