import Mathlib

set_option autoImplicit false

namespace Audit.A3322s21

def IsEdgeMetricGenerator {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u w x y : V, G.Adj u w → G.Adj x y → ¬ ((u = x ∧ w = y) ∨ (u = y ∧ w = x)) →
    ∃ s ∈ S, min (G.dist s u) (G.dist s w) ≠ min (G.dist s x) (G.dist s y)

def IsEdgeMetricBasis {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsEdgeMetricGenerator G S ∧ ∀ T : Finset V, IsEdgeMetricGenerator G T → S.card ≤ T.card

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.Connected →
    ∀ (S : Finset V) (k : ℕ), S.card = k → IsEdgeMetricBasis G S →
      ∀ v ∈ S, Nat.card (G.neighborSet v) ≤ 2 ^ (k - 1)

end Audit.A3322s21
