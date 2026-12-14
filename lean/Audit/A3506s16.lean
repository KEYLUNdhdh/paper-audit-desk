import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s16

def claim_1 : Prop :=
  ∀ (x : ℝ) (m : ℕ),
    0 ≤ x → x ≤ 1 → (1 - x) ^ m ≤ Real.exp (-(m : ℝ) * x)

end Audit.A3506s16
