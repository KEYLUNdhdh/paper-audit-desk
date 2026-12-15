import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2816s5

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (X : Type) [TopologicalSpace X] (Y : Type) [TopologicalSpace Y],
  ∀ (IsHyperplane : Set X → Prop),
  ∀ (IsConvex : Set X → Prop),
  ∀ (hull : Set X → Set X → Set X),
  ∀ (toHyperplane : Y → Set X),
  (∀ z : Y, IsHyperplane (toHyperplane z)) →
  ((∀ (L : Set X), IsClosed L → IsConnected L →
    ∀ (H H' : Set X), IsHyperplane H → IsHyperplane H' → H ≠ H' →
    Disjoint H L → Disjoint H' L →
    hull H L = hull H' L) ∧
   (∀ (Lstar : Set Y), IsClosed Lstar → IsConnected Lstar →
    let S : Set X := Set.univ \ ⋃ z ∈ Lstar, toHyperplane z
    (S = ∅ ∨ IsConnected S) ∧ IsConvex S))

end Audit.A2816s5
