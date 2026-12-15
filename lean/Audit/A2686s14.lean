import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2686s14

def claim_1 : Prop :=
  ∀ (q m M_card v_M : ℝ),
  q ≥ 2 →
  m > 0 →
  M_card * Real.sqrt (2 * m) ≥ (q - 1) * m / Real.sqrt 8 →
  M_card ≥ q * Real.sqrt m / 8

end Audit.A2686s14
