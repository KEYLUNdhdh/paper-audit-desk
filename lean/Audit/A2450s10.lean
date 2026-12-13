import Mathlib

set_option autoImplicit false

namespace Audit.A2450s10

def claim_1 : Prop :=
  ∀ n : Nat, 2 ≤ n →
    ((n + 1 : ℝ) * Real.log 10) < (10 : ℝ) ^ (n - 1)

end Audit.A2450s10
