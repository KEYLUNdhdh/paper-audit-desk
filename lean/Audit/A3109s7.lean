import Mathlib

set_option autoImplicit false

namespace Audit.A3109s7

def claim_1 : Prop :=
  ∀ v : ℝ,
    0 ≤ v ∧ v ≤ 1 →
    (v + 1) / 2 ^ (v + 1) ≥ v * (1 - v)

end Audit.A3109s7
