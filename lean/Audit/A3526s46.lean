import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s46

def hasPairwiseDisjointMembers
    (n s : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∃ f : Fin (s + 1) → Finset (Fin n),
    (∀ i, f i ∈ F) ∧
    ∀ i j, i ≠ j → ∀ x, x ∉ f i ∨ x ∉ f j

def claim_1 : Prop :=
  ∀ n k s : ℕ,
    0 < n ∧ 0 < k ∧ 0 < s ∧ k * (s + 1) ≤ n →
      ∃ F : Finset (Finset (Fin n)),
        (∀ A ∈ F, A.card = k) ∧
        F.card = max (Nat.choose n k - Nat.choose (n - s) k)
          (Nat.choose (k * (s + 1) - 1) k) ∧
        ¬ hasPairwiseDisjointMembers n s F

end Audit.A3526s46
