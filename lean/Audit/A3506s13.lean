import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s13

def claim_1 : Prop :=
  ∀ (p p' : ℝ),
    0 < p → p < 1 → 0 < p' → p' < 1 →
    1 - p = (1 - p') ^ 2 → p' ≥ p / 2

end Audit.A3506s13
