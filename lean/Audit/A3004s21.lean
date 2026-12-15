import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s21

def bar (z : ℂ) : ℂ := 1 - z

def claim_1 : Prop :=
  ∀ (x2 t : ℂ),
    x2 ≠ 0 →
    t + x2⁻¹ - 1 ≠ 0 →
    t + x2 - 1 ≠ 0 →
    ((1 - bar (x2⁻¹) * t) * (1 - x2⁻¹ * bar t) * (1 - bar (x2⁻¹) * bar t) /
      (t + x2⁻¹ - 1)) *
        ((1 - bar x2 * t) * (1 - x2 * bar t) * (1 - bar x2 * bar t) /
          (t + x2 - 1)) =
      ((1 - bar x2 * bar t) * (1 - bar x2 * t) / x2) ^ 2

end Audit.A3004s21
