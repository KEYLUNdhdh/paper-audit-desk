import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2878s2

noncomputable def turanEdges (n p : ℕ) : ℕ :=
  sSup {k | ∃ a : Fin p → ℕ, (∑ i, a i) = n ∧
    k = n * (n - 1) / 2 - ∑ i, a i * (a i - 1) / 2}

def hasClique {V : Type*} (m : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ s : Finset V, s.card = m ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y

noncomputable def numEdges {V : Type*} (G : SimpleGraph V) : ℕ :=
  G.edgeSet.ncard

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] (p n t : ℕ) (G : SimpleGraph V),
    1 ≤ p →
    1 ≤ n →
    Fintype.card V = n →
    ¬hasClique (p + 1) G →
    numEdges G ≥ turanEdges n p - t →
    ∃ f : V → Fin p,
      ((G.edgeSet \ (SimpleGraph.comap f (⊤ : SimpleGraph (Fin p))).edgeSet) ∪
        ((SimpleGraph.comap f (⊤ : SimpleGraph (Fin p))).edgeSet \ G.edgeSet)).ncard ≤ 3 * t

end Audit.A2878s2
