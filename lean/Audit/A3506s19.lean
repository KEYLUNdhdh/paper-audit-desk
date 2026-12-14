import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s19

def claim_1 : Prop :=
  ∀ (N : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 →
    Finset.sum (Finset.range (N + 1))
      (fun k => (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k)) = 1

end Audit.A3506s19
