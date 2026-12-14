import Mathlib

set_option autoImplicit false

namespace Audit.A3322s18

noncomputable def vertexEdgeDist {V : Type*} (G : SimpleGraph V) (v : V) (e : Sym2 V) : Nat :=
  min (G.dist v e.out.1) (G.dist v e.out.2)

def IsEdgeMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e1 e2 : Sym2 V, e1 ∈ G.edgeSet → e2 ∈ G.edgeSet → e1 ≠ e2 →
    ∃ w ∈ S, vertexEdgeDist G w e1 ≠ vertexEdgeDist G w e2

noncomputable def edgeMetricDimension {V : Type*} (G : SimpleGraph V) : Nat :=
  sInf {k : Nat | ∃ S : Finset V, IsEdgeMetricGenerator G S ∧ S.card = k}

noncomputable def claim_1 : Prop :=
  ∀ (n : Nat) (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj],
    G.Connected → Fintype.card V = n →
    (∃ v ∈ Finset.univ, G.degree v = n - 1) →
    edgeMetricDimension G = n - 1 ∨ edgeMetricDimension G = n - 2

end Audit.A3322s18
