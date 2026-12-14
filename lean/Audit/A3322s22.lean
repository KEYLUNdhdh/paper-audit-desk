import Mathlib

set_option autoImplicit false

namespace Audit.A3322s22

noncomputable def distToEdge {V : Type*} (G : SimpleGraph V) (s : V) (e : Sym2 V) : ℕ :=
  min (G.dist e.out.1 s) (G.dist e.out.2 s)

noncomputable def IsEdgeMetricGenerator {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ e1 ∈ G.edgeFinset, ∀ e2 ∈ G.edgeFinset, e1 ≠ e2 → ∃ s ∈ S, distToEdge G s e1 ≠ distToEdge G s e2

noncomputable def IsEdim {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  (∃ S : Finset V, IsEdgeMetricGenerator G S ∧ S.card = k) ∧ ∀ S : Finset V, IsEdgeMetricGenerator G S → k ≤ S.card

noncomputable def HasDiameter {V : Type*} (G : SimpleGraph V) (D : ℕ) : Prop :=
  (∀ u v : V, G.dist u v ≤ D) ∧ ∀ D' : ℕ, (∀ u v : V, G.dist u v ≤ D') → D ≤ D'

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k D : ℕ),
    G.Connected → IsEdim G k → HasDiameter G D → G.edgeFinset.card ≤ (D + 1) ^ k

end Audit.A3322s22
