import Mathlib

set_option autoImplicit false

namespace Audit.A3322s10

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
  isWheel : Nat → Bool

def Graph.edgeMetricGenerator (G : Graph) (S : Finset G.Vertex) : Prop :=
  ∀ e₁ e₂ : G.Edge, e₁ ≠ e₂ →
    ∃ w ∈ S, G.edgeDistance w e₁ ≠ G.edgeDistance w e₂

def claim_1 : Prop :=
  ∀ G : Graph, G.connected → G.isWheel 6 = true →
    G.edgeMetricDimension = 5 ∧
    G.metricDimension = 2 ∧
    G.edgeMetricDimension > 2 * G.metricDimension

end Audit.A3322s10
