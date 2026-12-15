import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3825s22

def claim_1 : Prop :=
  ∀ (k S N CE : ℝ), 1 ≤ k →
    Real.log (1 + k ^ 2 * S / (N + 1)) ≤ CE ∧
    CE ≤ Real.log (1 + (S + 1) / (N / k ^ 2 - 1))

end Audit.A3825s22
