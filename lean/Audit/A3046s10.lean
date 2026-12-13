import Mathlib

set_option autoImplicit false

namespace Audit.A3046s10

def einternal {V : Type*} [DecidableEq V] [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) : Nat :=
  (H.induce (S : Set V)).edgeFinset.card

def claim_1 : Prop :=
  ∀ {V : Type*} [DecidableEq V] [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A' B' A0 A B0 B : Finset V) (D D' : Nat),
    Disjoint A' B' →
    A' ∪ B' = Finset.univ →
    Disjoint A0 A →
    A0 ∪ A = A' →
    Disjoint B0 B →
    B0 ∪ B = B' →
    A.card = B.card →
    (∀ v ∈ A0 ∪ B0, H.degree v = D) →
    (∀ v ∈ A ∪ B, H.degree v = D') →
    (einternal H A' : ℚ) - (einternal H B' : ℚ) = ((A'.card : ℚ) - (B'.card : ℚ)) * (D : ℚ) / 2

end Audit.A3046s10
