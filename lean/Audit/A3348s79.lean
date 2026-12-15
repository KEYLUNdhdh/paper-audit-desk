import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s79

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p q n k m : ℕ) (D : Finset K),
    Nat.Prime p → Fintype.card K = q → D.card = n →
    1 ≤ k → k ≤ n → m ≤ n - k →
    ∀ u : Polynomial K,
      u ≠ 0 → u.natDegree = k + m →
      ∃ (c : K) (b : ℕ → K),
        c ≠ 0 ∧
        b 0 = 1 ∧
        ∀ i : ℕ, i ≤ k + m → (c • u).coeff (k + m - i) = (-1 : K) ^ i * b i

end Audit.A3348s79
