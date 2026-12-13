import Mathlib

set_option autoImplicit false

namespace Audit.A3046s12

noncomputable def nbrCount {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun u => u ∈ S ∧ G.Adj v u)).card

noncomputable def edgeCountIn {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (∑ v ∈ S, nbrCount G S v) / 2

def diffGraph {V : Type} (G H : SimpleGraph V) : SimpleGraph V :=
  G ⊓ Hᶜ

def Partition4 {V : Type} [DecidableEq V] [Fintype V]
    (A A0 B B0 : Finset V) : Prop :=
  Disjoint A A0 ∧ Disjoint A B ∧ Disjoint A B0 ∧
  Disjoint A0 B ∧ Disjoint A0 B0 ∧ Disjoint B B0 ∧
  A ∪ A0 ∪ B ∪ B0 = Finset.univ

def BalancedGraph {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (A A0 B B0 : Finset V) (D : ℤ) : Prop :=
  2 * ((edgeCountIn G (A0 ∪ A) : ℤ) - (edgeCountIn G (B0 ∪ B) : ℤ)) =
    (((A0 ∪ A).card : ℤ) - ((B0 ∪ B).card : ℤ)) * D ∧
  ∀ v ∈ A0 ∪ B0, (nbrCount G Finset.univ v : ℤ) = D

def PreFramework {V : Type} [DecidableEq V] [Fintype V]
    (eps ep : ℝ) (K : ℕ) (D : ℤ)
    (F G : SimpleGraph V) (A A0 B B0 : Finset V) : Prop :=
  Partition4 A A0 B B0 ∧
  BalancedGraph G A A0 B B0 D ∧
  ((edgeCountIn G (A0 ∪ A) : ℝ) ≤ eps * (Fintype.card V : ℝ) ^ 2 ∧
   (edgeCountIn G (B0 ∪ B) : ℝ) ≤ eps * (Fintype.card V : ℝ) ^ 2) ∧
  (A.card = B.card ∧ K ∣ A.card ∧
   ((A0.card + B0.card : ℕ) : ℝ) ≤ eps * (Fintype.card V : ℝ)) ∧
  ((∀ v ∈ A, (nbrCount F (A0 ∪ A) v : ℝ) ≤ ep * (Fintype.card V : ℝ)) ∧
   (∀ v ∈ B, (nbrCount F (B0 ∪ B) v : ℝ) ≤ ep * (Fintype.card V : ℝ)))

def claim_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V]
    (eps ep : ℝ) (K DG DH : ℕ)
    (F G H : SimpleGraph V) (A A0 B B0 : Finset V),
    0 < eps → 0 < ep →
    PreFramework eps ep K (DG : ℤ) F G A A0 B B0 →
    H ≤ F →
    (∀ v : V, nbrCount H Finset.univ v = DH) →
    BalancedGraph (G ⊓ H) A A0 B B0 (DH : ℤ) →
    PreFramework eps ep K ((DG : ℤ) - (DH : ℤ))
      (diffGraph F H) (diffGraph G H) A A0 B B0

end Audit.A3046s12
