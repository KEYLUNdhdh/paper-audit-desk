import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s37

open Finset

def claim_1 : Prop :=
  ∀ (n k s q : ℕ),
    s > 0 → k > 0 → q > s → n = q * k →
    ∀ (A : Fin q → Finset (Fin n)),
      (∀ i, (A i).card = k) →
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
      (⋃ i, (A i : Set (Fin n))) = Set.univ →
      ∀ (F : Finset (Finset (Fin n))),
        (∀ X ∈ F, X.card = k) →
        (∀ M ⊆ F, (∀ X ∈ M, ∀ Y ∈ M, X ≠ Y → Disjoint X Y) → M.card ≤ s) →
        (Finset.filter (fun X => X ∈ F) (Finset.image A Finset.univ)).card ≤ s

end Audit.A3526s37
