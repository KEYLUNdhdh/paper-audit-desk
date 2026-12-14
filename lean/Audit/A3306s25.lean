import Mathlib

set_option autoImplicit false

namespace Audit.A3306s25

def claim_1 : Prop :=
  ∀ (n : ℕ) (x ω : ℂ), ω ^ 3 = 1 → ω ≠ 1 →
    (∑ k ∈ Finset.range n,
      ((Nat.choose (3 * n) (3 * k + 1) : ℂ) * x ^ (3 * k + 1))) =
    (1 / 3 : ℂ) * ∑ j ∈ Finset.range 3, ω ^ (2 * j) * (1 + ω ^ j) ^ (3 * n)

end Audit.A3306s25
