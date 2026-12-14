import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s20

def claim_1 : Prop :=
  ∀ (n k : ℕ),
    1 ≤ k ∧ k ≤ n →
      ((n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k)

end Audit.A3506s20
