import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s21

def IsEdgeMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u w u' w' : V, G.Adj u w → G.Adj u' w' →
    ((u ≠ u' ∨ w ≠ w') ∧ (u ≠ w' ∨ w ≠ u')) →
    ∃ s ∈ S, min (G.dist s u) (G.dist s w) ≠ min (G.dist s u') (G.dist s w')

def IsEdgeMetricBasis {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsEdgeMetricGenerator G S ∧
    ∀ T : Finset V, IsEdgeMetricGenerator G T → S.card ≤ T.card

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected →
    ∀ (S : Finset V) (k : ℕ),
      IsEdgeMetricBasis G S → S.card = k →
      ∀ v ∈ S, (G.neighborSet v).ncard ≤ 2 ^ (k - 1)

end Audit.A3322s21
