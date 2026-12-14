import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s46

def claim_1 : Prop :=
  ∀ (n k s : ℕ), 0 < k → 0 < s → k * (s + 1) ≤ n →
  ∃ (F : Finset (Finset (Fin n))),
    (∀ A ∈ F, A.card = k) ∧
    (∀ (M : Finset (Finset (Fin n))),
      (∀ A ∈ M, A ∈ F) →
      (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) →
      M.card ≤ s) ∧
    F.card ≥ max (Nat.choose n k - Nat.choose (n - s) k) (Nat.choose (k * (s + 1) - 1) k)

end Audit.A3526s46
