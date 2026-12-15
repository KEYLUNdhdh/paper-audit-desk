import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s20

noncomputable def vertexEdgeDist {V : Type*} (G : SimpleGraph V) (w : V) (u v : V) : ℕ :=
  min (G.dist w u) (G.dist w v)

def IsEdgeMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u v x y : V, G.Adj u v → G.Adj x y →
    (u ≠ x ∨ v ≠ y) → (u ≠ y ∨ v ≠ x) →
    ∃ w ∈ S, vertexEdgeDist G w u v ≠ vertexEdgeDist G w x y

noncomputable def edgeMetricDim {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsEdgeMetricGenerator G S}

noncomputable def maxDeg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (fun v => G.degree v)

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected →
    (Nat.ceil (Real.logb 2 (maxDeg G : ℝ)) : ℕ) ≤ edgeMetricDim G

end Audit.A3322s20
