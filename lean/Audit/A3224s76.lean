import Mathlib

set_option autoImplicit false

namespace Audit.A3224s76

def naturalMinimumSatisfying (k n : ℕ) : Prop :=
  k * k + k + 1 ≥ n ∧
  ∀ j : ℕ, j < k → j * j + j + 1 < n

def claim_1 : Prop :=
  ∀ n k : ℕ,
    naturalMinimumSatisfying k n →
    (k : Real) ^ 2 - (k : Real) + 2 ≤ (n : Real) ∧
    (n : Real) ≤ (k : Real) ^ 2 + (k : Real) + 1

end Audit.A3224s76
