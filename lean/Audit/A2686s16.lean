import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2686s16

def claim_1 : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
  n ≥ 1 →
  (∀ i, x i ≥ 0) →
  ∑ i, (x i) * (x i - 1) / 2 ≥ (n : ℝ) * ((∑ i, x i) / (n : ℝ)) * ((∑ i, x i) / (n : ℝ) - 1) / 2

end Audit.A2686s16
