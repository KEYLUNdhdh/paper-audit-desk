import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s17

def claim_1 : Prop :=
  ∀ (p : ℝ) (k n : ℕ),
    0 ≤ p ∧ p ≤ 1 ∧ 1 ≤ k ∧ k ≤ n →
      (1 - (1 - p) ^ k) ^ (n - k) ≤
        Real.exp (-((n - k : ℕ) : ℝ) * (1 - p) ^ k)

end Audit.A3506s17
