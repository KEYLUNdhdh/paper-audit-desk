import Mathlib

set_option autoImplicit false

namespace Audit.A3348s53

def IsUnimodalSeq (a : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ m, m ≤ n ∧ (∀ i, i < m → a i ≤ a (i + 1)) ∧ (∀ i, m ≤ i → i < n → a (i + 1) ≤ a i)
def claim_1 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℝ),
    (∀ i, i ≤ n → 0 < a i) →
    (∀ i, 0 < i → i < n → (Real.log (a (i - 1)) + Real.log (a (i + 1))) / 2 ≤ Real.log (a i)) →
    ((∀ i, 0 < i → i < n → a (i - 1) * a (i + 1) ≤ (a i) ^ 2) ∧ IsUnimodalSeq a n)

end Audit.A3348s53
