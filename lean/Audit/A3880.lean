import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3880

open Function Set
/-- Lemma (P. Hall's marriage theorem, th:hall): Fix a bipartite graph G on vertex
    sets L and R (with |L| <= |R|). There exists a matching that entirely covers L
    if and only if for every subset S subseteq L, |S| <= |N_G(S)|, where N_G(S) is
    the set of neighbors of vertices in S. -/
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ (L R : Set V),
      G.IsBipartiteWith L R →
      L.ncard ≤ R.ncard →
      ((∃ M : G.Subgraph, L ⊆ M.verts ∧ M.IsMatching) ↔
        (∀ s ⊆ L, s.ncard ≤ (⋃ x ∈ s, G.neighborSet x).ncard))

end Audit.A3880
