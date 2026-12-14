import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s52

def k_core (n k : ℕ) (L : Set (Fin n → ℕ)) : Prop :=
  ∃ (S : Finset (Fin n)), S.card = k ∧ ∀ v ∈ L, ¬ (Finset.filter (fun i => v i ≠ 0) Finset.univ ⊆ S)

def claim_1 : Prop := ∀ (n k r d : ℕ),
  2 ≤ d → (r + 1) ∣ n →
  n - k = (k + r - 1) / r + d - 2 →
  let t := n / (r + 1)
  ∀ (partition : Fin t → Finset (Fin n)),
    (∀ i : Fin t, (partition i).card = r + 1) →
    (∀ i j : Fin t, i ≠ j → Disjoint (partition i) (partition j)) →
    (Finset.biUnion Finset.univ partition = Finset.univ) →
    ∃ (K : Finset (Fin n)), K.card = k ∧ ∀ i : Fin t, ¬ ((partition i) ⊆ K)

end Audit.A3759s52
