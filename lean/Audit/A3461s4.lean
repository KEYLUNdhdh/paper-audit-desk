import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s4

def isDominating {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v ∉ S → ∃ u ∈ S, G.Adj v u
def isTotalDominating {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ u ∈ S, G.Adj v u
noncomputable def dominationNumber {V : Type} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ S : Finset V, ⨅ _ : isDominating G S, (S.card : ℕ∞)
noncomputable def totalDominationNumber {V : Type} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ S : Finset V, ⨅ _ : isTotalDominating G S, (S.card : ℕ∞)
def isTransversal {V : Type} (E : Finset (Finset V)) (T : Finset V) : Prop :=
  ∀ e ∈ E, ∃ u ∈ T, u ∈ e
noncomputable def transversalNumber {V : Type} (E : Finset (Finset V)) : ℕ∞ :=
  ⨅ T : Finset V, ⨅ _ : isTransversal E T, (T.card : ℕ∞)
def openNeighborhoodEdges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.image fun x => Finset.univ.filter fun u => G.Adj x u
def closedNeighborhoodEdges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.image fun x => insert x (Finset.univ.filter fun u => G.Adj x u)
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    totalDominationNumber G = transversalNumber (openNeighborhoodEdges G) ∧
    dominationNumber G = transversalNumber (closedNeighborhoodEdges G)

end Audit.A3461s4
