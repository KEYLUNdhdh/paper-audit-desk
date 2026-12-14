import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s26

noncomputable def mFun (n k s : ℕ) : ℕ :=
  sSup {r : ℕ | ∃ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) ∧ (¬ ∃ B : Finset (Finset (Fin n)), B ⊆ F ∧ B.card = s + 1 ∧ ∀ A ∈ B, ∀ C ∈ B, A ≠ C → Disjoint A C) ∧ r = F.card}

def claim_1 : Prop :=
  ∀ n k s : ℕ, 0 < n ∧ 0 < k ∧ 0 < s ∧ k * (s + 1) ≤ n →
    mFun n k s ≤ s * Nat.choose (n - 1) (k - 1)

end Audit.A3526s26
