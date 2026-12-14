import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s39

/-- A matching of size m in a family F ⊆ (Fin n) choose k -/
def isMatchingOf (n k m : ℕ) (F : Set (Finset (Fin n))) : Prop :=
  ∃ M : Finset (Finset (Fin n)), M.card = m ∧ (∀ A ∈ M, A ∈ F) ∧
    (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)

/-- The Erdős Matching Conjecture upper bound: m(n,k,s) = C(n,k) - C(n-s,k) -/
def EMC_bound (n k s : ℕ) : Prop :=
  (∀ F : Set (Finset (Fin n)), (∀ A ∈ F, A.card = k) →
    (¬ isMatchingOf n k (s + 1) F) →
    Set.ncard F ≤ Nat.choose n k - Nat.choose (n - s) k) ∧
  (∃ F : Set (Finset (Fin n)), (∀ A ∈ F, A.card = k) ∧
    (¬ isMatchingOf n k (s + 1) F) ∧
    Set.ncard F = Nat.choose n k - Nat.choose (n - s) k)

/-- Theorem 14 (thm1v1): For any ε > 0 there exists s₀, such that for any
    s ≥ s₀ and n ≥ s + (1.666 + ε)s(k-1) the conclusion of Theorem 1 is valid. -/
def claim_1 : Prop :=
  ∀ (ε : ℝ), ε > 0 → ∃ (s₀ : ℕ), ∀ (k : ℕ), ∀ (s : ℕ), s ≥ s₀ →
    ∀ (n : ℕ), n ≥ k * (s + 1) →
    (n : ℝ) ≥ (s : ℝ) + (1.666 + ε) * (s : ℝ) * ((k : ℝ) - 1) →
    EMC_bound n k s

end Audit.A3526s39
