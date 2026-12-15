import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s50

/-- The incomplete Lehmer-Euler numbers are defined for m ≥ 1 by
    their exponential generating functions.  The paper notes:
    W_{n,≤m} = W_{n,≥m} = 0  iff  3 ∤ n. -/
def claim_1 : Prop :=
  ∀ (W_le W_ge : ℕ → ℕ → ℚ),
    (∀ m n : ℕ, m ≥ 1 →
      (W_le n m = 0 ∧ W_ge n m = 0) ↔ ¬ (3 ∣ n))

end Audit.A3306s50
