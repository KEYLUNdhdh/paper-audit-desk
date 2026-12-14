import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s8

def delta2 (q m : ℕ) : ℤ := ((q : ℤ) - 1) * (q : ℤ) ^ (m - 1) - 1 - (q : ℤ) ^ ((m - 1) / 2)
def claim_1 : Prop :=
  ∀ (q m p e : ℕ), Nat.Prime p → q = p ^ e → 1 < m →
    ∃ (k d : ℕ),
      k ≤ q ^ m - 1 ∧
      delta2 q m ≤ (d : ℤ) ∧
      (Odd m → k = 2 * m + 1) ∧
      (Even m → 2 * k = 3 * m + 2) ∧
      (Nat.Prime q → (d : ℤ) = delta2 q m)

end Audit.A3424s8
