import Mathlib

set_option autoImplicit false

namespace Audit.A2765s6

structure PaperGraph where
  n : ℕ
  n_pos : 0 < n
  adj : Fin n → Fin n → Prop
  adj_symmetric : ∀ x y : Fin n, adj x y ↔ adj y x
  adj_irreflexive : ∀ x : Fin n, ¬ adj x x
  complementQMatrixRadius : ℝ

def ContainsHamiltonianPath (G : PaperGraph) : Prop :=
  ∃ p : Fin G.n → Fin G.n,
    Function.Injective p ∧
      ∀ i : Fin G.n,
        i.val + 1 < G.n →
          ∃ j : Fin G.n,
            j.val = i.val + 1 ∧ G.adj (p i) (p j)

def ContainsHamiltonianCycle (G : PaperGraph) : Prop :=
  ∃ p : Fin G.n → Fin G.n,
    Function.Injective p ∧
      ∀ i : Fin G.n,
        ∃ j : Fin G.n,
          j.val = (i.val + 1) % G.n ∧ G.adj (p i) (p j)

def IsUnionOfTwoDisjointCompleteGraphs (G : PaperGraph) : Prop :=
  ∃ A B : Finset (Fin G.n),
    Disjoint A B ∧
      A ∪ B = Finset.univ ∧
      0 < A.card ∧
      0 < B.card ∧
      (∀ x y : Fin G.n,
        G.adj x y ↔ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))

def IsUnionOfTwoCompleteGraphsWithCommonVertex (G : PaperGraph) : Prop :=
  ∃ A B : Finset (Fin G.n),
    A ∪ B = Finset.univ ∧
      (A ∩ B).card = 1 ∧
      0 < A.card ∧
      0 < B.card ∧
      (∀ x y : Fin G.n,
        G.adj x y ↔ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))

def IsCompleteBipartiteGraph (G : PaperGraph) (a b : ℕ) : Prop :=
  ∃ A B : Finset (Fin G.n),
    A.card = a ∧
      B.card = b ∧
      Disjoint A B ∧
      A ∪ B = Finset.univ ∧
      (∀ x y : Fin G.n,
        G.adj x y ↔ (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))

def claim_1 : Prop :=
  ∀ G : PaperGraph,
    (G.complementQMatrixRadius ≤ G.n →
      (ContainsHamiltonianPath G ∨
        IsUnionOfTwoDisjointCompleteGraphs G ∨
        (G.n % 2 = 0 ∧
          IsCompleteBipartiteGraph G (G.n / 2 - 1) (G.n / 2 + 1)))) ∧
    (G.complementQMatrixRadius ≤ (G.n - 1 : ℝ) →
      (ContainsHamiltonianCycle G ∨
        IsUnionOfTwoCompleteGraphsWithCommonVertex G ∨
        (G.n % 2 = 1 ∧
          IsCompleteBipartiteGraph G (G.n / 2) (G.n / 2 + 1))))

end Audit.A2765s6
