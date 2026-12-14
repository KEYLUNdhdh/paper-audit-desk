import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s7

noncomputable def totalDom {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, (∀ v : V, ∃ u : V, u ∈ S ∧ G.Adj u v) ∧ S.card = n}
noncomputable def pairedDom {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V,
    (∀ v : V, ∃ u : V, u ∈ S ∧ G.Adj u v) ∧
    (∃ f : V → V, ∀ v : V, v ∈ S → f v ∈ S ∧ G.Adj v (f v) ∧ f (f v) = v) ∧
    S.card = n}
noncomputable def totalRestrainedDom {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V,
    (∀ v : V, ∃ u : V, u ∈ S ∧ G.Adj u v) ∧
    (∀ v : V, v ∉ S → ∃ u : V, u ∉ S ∧ G.Adj u v) ∧
    S.card = n}
def prismGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Fin 2) :=
  SimpleGraph.fromRel fun p q =>
    (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)
def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
    G.IsBipartite →
    totalDom (prismGraph G) = pairedDom (prismGraph G) ∧
    totalDom (prismGraph G) = totalRestrainedDom (prismGraph G)

end Audit.A3461s7
