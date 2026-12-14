import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s1

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (p m : ℕ),
    Nat.Prime p → 3 < p → p % 2 = 1 → 0 < m →
    Fintype.card K = p ^ m →
    (((p ^ m) % 3 = 2 →
      ¬ ∃ x : K, x ≠ 0 ∧ x * x = (-3 : K)) ∧
    ((p ^ m) % 3 ≠ 2 →
      ∃ x : K, x ≠ 0 ∧ x * x = (-3 : K)))

end Audit.A3394s1
