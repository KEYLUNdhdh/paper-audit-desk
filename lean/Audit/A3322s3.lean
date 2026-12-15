import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s3

noncomputable def edgeDist {V : Type} (G : SimpleGraph V) (e : Sym2 V) (v : V) : ℕ :=
  min (G.dist e.out.1 v) (G.dist e.out.2 v)

def IsEdgeMetricGenerator {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e₁ e₂ : Sym2 V, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    ∃ w ∈ S, edgeDist G e₁ w ≠ edgeDist G e₂ w

def IsMetricGenerator {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x y : V, x ≠ y → ∃ w ∈ S, G.dist w x ≠ G.dist w y

noncomputable def edim {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsEdgeMetricGenerator G S}

noncomputable def dimV {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsMetricGenerator G S}

noncomputable def legCount {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : ℕ :=
  Nat.card {u : V // G.Adj v u ∧ ∀ x : V,
    (∃ p : G.Walk u x, v ∉ p.support) → G.degree x ≤ 2}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsTree → (¬ ∀ v : V, G.degree v ≤ 2) →
    edim G = dimV G ∧
    edim G = ∑ v ∈ Finset.univ.filter (fun v => 1 < legCount G v), (legCount G v - 1)

end Audit.A3322s3
