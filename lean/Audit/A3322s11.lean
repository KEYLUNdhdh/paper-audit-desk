import Mathlib

set_option autoImplicit false

namespace Audit.A3322s11

structure Graph where
  Vertex : Type
  Edge : Type
  order : Nat
  connected : Prop
  distance : Vertex → Vertex → Nat
  edgeEndpoints : Edge → Vertex × Vertex
  edgeDistance : Vertex → Edge → Nat
  edgeDistance_eq_min : ∀ v e,
    edgeDistance v e =
      min (distance v (edgeEndpoints e).1) (distance v (edgeEndpoints e).2)
  metricDimension : Nat
  edgeMetricDimension : Nat

def Graph.edgeMetricGenerator (G : Graph) (S : Finset G.Vertex) : Prop :=
  ∀ e₁ e₂ : G.Edge, e₁ ≠ e₂ →
    ∃ w ∈ S, G.edgeDistance w e₁ ≠ G.edgeDistance w e₂

def claim_1 : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    ∃ G : Graph, G.connected ∧
      G.edgeMetricDimension - G.metricDimension ≥ q

end Audit.A3322s11
