import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s22

def bar (z : ℂ) : ℂ := 1 - z

def claim_1 : Prop :=
  ∀ (x2 : ℂ),
    x2 ≠ 0 →
    1 - 2 * x2⁻¹ ≠ 0 →
    1 - 2 * x2 ≠ 0 →
    x2 + x2⁻¹ - 1 ≠ 0 →
    ((x2⁻¹) ^ 2 / (1 - 2 * x2⁻¹)) *
        ((x2 ^ 2) / (1 - 2 * x2)) *
        ((1 - bar (x2⁻¹) * x2) * (1 - x2⁻¹ * bar x2) *
          (1 - bar (x2⁻¹) * bar x2) / (x2 + x2⁻¹ - 1)) =
      1

end Audit.A3004s22
