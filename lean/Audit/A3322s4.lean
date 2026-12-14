import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s4

def MetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x y : V, x ≠ y → ∃ s ∈ S, G.dist s x ≠ G.dist s y

def EdgeMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u₁ w₁ u₂ w₂ : V, G.Adj u₁ w₁ → G.Adj u₂ w₂ →
    ¬ ((u₁ = u₂ ∧ w₁ = w₂) ∨ (u₁ = w₂ ∧ w₁ = u₂)) →
    ∃ s ∈ S, min (G.dist s u₁) (G.dist s w₁) ≠ min (G.dist s u₂) (G.dist s w₂)

noncomputable def dimGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ MetricGenerator G S}

noncomputable def edimGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ EdgeMetricGenerator G S}

def claim_1 : Prop :=
  ∀ r t : ℕ, r ≥ t → t ≥ 2 →
    edimGraph (SimpleGraph.boxProd (SimpleGraph.pathGraph r) (SimpleGraph.pathGraph t)) = 2 ∧
    dimGraph (SimpleGraph.boxProd (SimpleGraph.pathGraph r) (SimpleGraph.pathGraph t)) = 2

end Audit.A3322s4
