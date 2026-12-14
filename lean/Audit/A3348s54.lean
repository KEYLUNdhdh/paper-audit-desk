import Mathlib

set_option autoImplicit false

namespace Audit.A3348s54

def IsUnimodalSeq (a : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ m, m ≤ n ∧ (∀ i, i < m → a i ≤ a (i + 1)) ∧ (∀ i, m ≤ i → i < n → a (i + 1) ≤ a i)
def claim_1 : Prop :=
  ∀ (k : ℕ) (a : ℕ → ℝ),
    (∀ i, i ≤ k → 0 ≤ a i) →
    IsUnimodalSeq a k →
    ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * a i ≤
      (Finset.range (k + 1)).sup' (by simp) a

end Audit.A3348s54
