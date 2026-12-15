import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2686s8

def claim_1 : Prop :=
  ∀ n : ℕ, n ≥ 1 → ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p < 2 * n

end Audit.A2686s8
