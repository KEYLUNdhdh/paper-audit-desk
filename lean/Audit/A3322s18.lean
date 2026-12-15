import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s18

def IsEdgeMetricGenerator {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u w x y : V, G.Adj u w → G.Adj x y →
    ¬ ((u = x ∧ w = y) ∨ (u = y ∧ w = x)) →
    ∃ s ∈ S, min (G.dist s u) (G.dist s w) ≠ min (G.dist s x) (G.dist s y)

noncomputable def edgeMetricDimension {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, IsEdgeMetricGenerator G S ∧ S.card = k}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ),
    G.Connected → Fintype.card V = n →
    (∃ v : V, G.degree v = n - 1) →
    edgeMetricDimension G = n - 1 ∨ edgeMetricDimension G = n - 2

end Audit.A3322s18
