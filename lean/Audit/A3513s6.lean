import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3513s6

def neighFinset {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter fun u => G.Adj v u

def deg {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) : ℕ :=
  (neighFinset (G := G) v).card

def closedNeighFinset {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) : Finset V :=
  Insert.insert v (neighFinset (G := G) v)

def n2Finset {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) : Finset V :=
  ((neighFinset (G := G) v).biUnion fun u => neighFinset (G := G) u) \ closedNeighFinset (G := G) v

def outerFinset {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (v u : V) : Finset V :=
  (neighFinset (G := G) u) ∩ (n2Finset (G := G) v)

def extendingChildrenFinset {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) : Finset V :=
  (neighFinset (G := G) v).filter fun u => (outerFinset (G := G) v u).card = 1

def sFinset {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) : Finset V :=
  Insert.insert v ((extendingChildrenFinset (G := G) v).biUnion fun u => outerFinset (G := G) v u)

def isUnconfined {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) : Prop :=
  (∃ u ∈ neighFinset (G := G) v, (outerFinset (G := G) v u).card = 0) ∨
    (∃ a ∈ sFinset (G := G) v, ∃ b ∈ sFinset (G := G) v, a ≠ v ∧ b ≠ v ∧ a ≠ b ∧ G.Adj a b)

def isCompleteKIndependent {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (A : Finset V) (k : ℕ) : Prop :=
  A.card = k ∧ (∀ v ∈ A, deg (G := G) v = k + 1) ∧
    (∀ a ∈ A, ∀ b ∈ A, neighFinset (G := G) a = neighFinset (G := G) b)

def isCliqueFinset {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (C : Finset V) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b

def isComponentFinset {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} (C : Finset V) : Prop :=
  C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ C, G.Reachable x y) ∧
    (∀ x ∈ C, ∀ y ∉ C, ¬ G.Adj x y)

def twoDisjointCliquesAt {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (C : Finset V) (v : V) (r s : ℕ) : Prop :=
  ∃ C1 ⊆ C, ∃ C2 ⊆ C, v ∈ C1 ∧ v ∈ C2 ∧ C1.card = r ∧ C2.card = s ∧
    isCliqueFinset (G := G) C1 ∧ isCliqueFinset (G := G) C2 ∧
    (∀ a ∈ C1, ∀ b ∈ C1, a ≠ b → G.Adj a b → ¬ (a ∈ C2 ∧ b ∈ C2))

def isLineGraph4RegularComponent {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (C : Finset V) : Prop :=
  (∀ v ∈ C, deg (G := G) v = 6) ∧ ∀ v ∈ C, twoDisjointCliquesAt (G := G) C v 4 4

def isLineGraph45BipartiteComponent {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (C : Finset V) : Prop :=
  (∀ v ∈ C, deg (G := G) v = 7) ∧ ∀ v ∈ C, twoDisjointCliquesAt (G := G) C v 4 5

def isLineGraph5RegularComponent {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (C : Finset V) : Prop :=
  (∀ v ∈ C, deg (G := G) v = 8) ∧ ∀ v ∈ C, twoDisjointCliquesAt (G := G) C v 5 5

def isReducedGraph {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] : Prop :=
  (∀ v, ¬ isUnconfined (G := G) v) ∧
  (∀ A : Finset V, ∀ k : ℕ, (k = 1 ∨ k = 2) → ¬ isCompleteKIndependent (G := G) A k) ∧
  (∀ C : Finset V, isComponentFinset (G := G) C →
    ¬ (isLineGraph4RegularComponent (G := G) C ∨ isLineGraph45BipartiteComponent (G := G) C ∨
      isLineGraph5RegularComponent (G := G) C))

def maxDegreeEq {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (t : ℕ) : Prop :=
  (∀ v, deg (G := G) v ≤ t) ∧ (∃ v, deg (G := G) v = t)

def fCount {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) : ℕ :=
  (((closedNeighFinset (G := G) v) ×ˢ (n2Finset (G := G) v)).filter fun p => G.Adj p.1 p.2).card

def qCount {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) (t : ℕ) : ℕ :=
  ((n2Finset (G := G) v).filter fun z => deg (G := G) z < t).card

def kCount {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) (i : ℕ) : ℕ :=
  ((neighFinset (G := G) v).filter fun u => deg (G := G) u = i).card

def shortEdge {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (t : ℕ) (v v' : V) : Prop :=
  G.Adj v v' ∧
  (((t = 6) ∧ deg (G := G) v = 6 ∧ (deg (G := G) v' = 5 ∨ deg (G := G) v' = 6) ∧
      3 ≤ ((neighFinset (G := G) v) ∩ (neighFinset (G := G) v')).card) ∨
   (((t = 7) ∨ (t = 8)) ∧ deg (G := G) v = t ∧ deg (G := G) v' = t ∧
      4 ≤ ((neighFinset (G := G) v) ∩ (neighFinset (G := G) v')).card))

def optimalVertex {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (t : ℕ) (v : V) : Prop :=
  ((t = 6) ∧ deg (G := G) v = 6 ∧
    ((1 ≤ kCount (G := G) v 3 ∨ kCount (G := G) v 6 ≤ 3) ∨
     (kCount (G := G) v 6 = 4 ∧ kCount (G := G) v 5 ≤ 1) ∨
     (kCount (G := G) v 6 = 4 ∧ kCount (G := G) v 5 = 2 ∧
       17 ≤ (fCount (G := G) v : ℤ) + ((fCount (G := G) v : ℤ) - (n2Finset (G := G) v).card) + (qCount (G := G) v t : ℤ)) ∨
     (kCount (G := G) v 6 = 5 ∧ kCount (G := G) v 4 = 1 ∧
       18 ≤ (fCount (G := G) v : ℤ) + ((fCount (G := G) v : ℤ) - (n2Finset (G := G) v).card) + (qCount (G := G) v t : ℤ)) ∨
     (kCount (G := G) v 6 = 5 ∧ kCount (G := G) v 5 = 1 ∧
       19 ≤ (fCount (G := G) v : ℤ) + ((fCount (G := G) v : ℤ) - (n2Finset (G := G) v).card) + (qCount (G := G) v t : ℤ)) ∨
     (kCount (G := G) v 6 = 6 ∧
       22 ≤ (fCount (G := G) v : ℤ) + ((fCount (G := G) v : ℤ) - (n2Finset (G := G) v).card) + (qCount (G := G) v t : ℤ)))) ∨
  ((t = 7) ∧ deg (G := G) v = 7 ∧
    (((extendingChildrenFinset (G := G) v).card ≥ 1) ∨ (kCount (G := G) v 7 ≤ 5) ∨
     (kCount (G := G) v 7 = 6 ∧
       22 - 2 * (kCount (G := G) v 3 : ℤ) - (kCount (G := G) v 4 : ℤ) ≤
         (fCount (G := G) v : ℤ) + ((fCount (G := G) v : ℤ) - (n2Finset (G := G) v).card)) ∨
     (kCount (G := G) v 7 = 7 ∧
       26 ≤ (fCount (G := G) v : ℤ) + ((fCount (G := G) v : ℤ) - (n2Finset (G := G) v).card)))) ∨
  ((t = 8) ∧ deg (G := G) v = 8 ∧
    ((kCount (G := G) v 8 ≤ 7) ∨
     (kCount (G := G) v 8 = 8 ∧
       36 ≤ (fCount (G := G) v : ℤ) + ((fCount (G := G) v : ℤ) - (n2Finset (G := G) v).card))))

def claim_1 : Prop :=
  ∀ {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ),
    (t = 6 ∨ t = 7 ∨ t = 8) →
    isReducedGraph (G := G) →
    maxDegreeEq (G := G) t →
    (∀ v v', ¬ shortEdge (G := G) t v v') →
    ∃ v, optimalVertex (G := G) t v

end Audit.A3513s6
