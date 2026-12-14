import Mathlib

set_option autoImplicit false

namespace Audit.A3322s1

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
  isPath : Bool
  isCycle : Bool
  isComplete : Bool

def Graph.edgeMetricGenerator (G : Graph) (S : Finset G.Vertex) : Prop :=
  ∀ e₁ e₂ : G.Edge, e₁ ≠ e₂ →
    ∃ w ∈ S, G.edgeDistance w e₁ ≠ G.edgeDistance w e₂

def claim_1 : Prop :=
  (∀ (G : Graph) (n : ℕ),
    G.connected →
    2 ≤ n →
    G.order = n →
    G.isPath = true →
    G.edgeMetricDimension = 1 ∧ G.metricDimension = 1) ∧
  (∀ (G : Graph) (n : ℕ),
    G.connected →
    2 ≤ n →
    G.order = n →
    G.isCycle = true →
    G.edgeMetricDimension = 2 ∧ G.metricDimension = 2) ∧
  (∀ (G : Graph) (n : ℕ),
    G.connected →
    2 ≤ n →
    G.order = n →
    G.isComplete = true →
    G.edgeMetricDimension = n - 1 ∧ G.metricDimension = n - 1) ∧
  (∀ G : Graph,
    G.connected →
    (G.edgeMetricDimension = 1 ↔
      ∃ n : ℕ, 2 ≤ n ∧ G.order = n ∧ G.isPath = true))

end Audit.A3322s1
