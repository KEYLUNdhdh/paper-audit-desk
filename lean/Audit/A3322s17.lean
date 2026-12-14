import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s17

def IsEdgeMetricGenerator {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u1 v1 u2 v2 : V, G.Adj u1 v1 → G.Adj u2 v2 → ({u1, v1} : Finset V) ≠ {u2, v2} →
    ∃ w ∈ S, min (G.dist u1 w) (G.dist v1 w) ≠ min (G.dist u2 w) (G.dist v2 w)

noncomputable def edim {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsEdgeMetricGenerator G S ∧ S.card = k}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ),
    G.Connected → Fintype.card V = n → edim G = n - 1 →
    ∀ u v : V, u ≠ v → ∃ w : V, G.Adj u w ∧ G.Adj v w

end Audit.A3322s17
