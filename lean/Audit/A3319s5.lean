import Mathlib

set_option autoImplicit false

namespace Audit.A3319s5

def IsChainFor (r : (ℝ × ℝ) → (ℝ × ℝ) → Prop) (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, p ≠ q → r p q ∨ r q p

def IsAntichainFor (r : (ℝ × ℝ) → (ℝ × ℝ) → Prop) (A : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ r p q ∧ ¬ r q p

noncomputable def claim_1 : Prop :=
  ∀ (n n0 k i : ℕ) (α : ℝ) (P : Finset (ℝ × ℝ)) (a b : ℝ × ℝ)
    (r : (ℝ × ℝ) → (ℝ × ℝ) → Prop),
    n0 ≤ n →
    2 ≤ i →
    i ≤ k + 1 →
    α = 3 * (n : ℝ) ^ ((-1 : ℝ) / 3) * Real.logb 2 (n : ℝ) →
    (∀ p ∈ P, ∀ q ∈ P, ∀ s ∈ P,
      p ≠ q → p ≠ s → q ≠ s →
      ¬ (s ∈ affineSpan ℝ {p, q})) →
    (∀ p q,
      r p q ↔ p ≠ q ∧ q ∈ convexHull ℝ {a, b, p}) →
    (∀ p ∈ P, ¬ r p p) →
    (∀ p ∈ P, ∀ q ∈ P, ∀ s ∈ P, r p q → r q s → r p s) →
    (∃ C ⊆ P,
      IsChainFor r C ∧ (P.card : ℝ) ^ (1 - α) ≤ (C.card : ℝ)) ∨
    (∃ A ⊆ P,
      IsAntichainFor r A ∧ (P.card : ℝ) ^ α ≤ (A.card : ℝ))

end Audit.A3319s5
