import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s5

noncomputable def gammaDom {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, (∀ v : V, v ∈ S ∨ ∃ u : V, u ∈ S ∧ G.Adj u v) ∧ S.card = n}
noncomputable def totalDom {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, (∀ v : V, ∃ u : V, u ∈ S ∧ G.Adj u v) ∧ S.card = n}
def prismGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Fin 2) :=
  SimpleGraph.fromRel fun p q =>
    (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)
def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    G.IsBipartite → G.Connected → 2 ≤ Fintype.card V →
    totalDom (prismGraph G) ≤ 2 * gammaDom G

end Audit.A3461s5
