import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3069s8

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X]
    (H lam : ℝ → ℝ → ℝ) (s δ : ℝ),
    0 ≤ s → 0 < δ → H (6 * δ) s ≤ (6 : ℝ) ^ s * lam δ s

end Audit.A3069s8
