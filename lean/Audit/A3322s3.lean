import Mathlib

set_option autoImplicit false

namespace Audit.A3322s3

def IsMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x y : V, x ≠ y → ∃ w ∈ S, G.dist w x ≠ G.dist w y

noncomputable def edgeDist {V : Type*} (G : SimpleGraph V) (e : Sym2 V) (v : V) : ℕ :=
  min (G.dist e.out.1 v) (G.dist e.out.2 v)

def IsEdgeMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet, e₁ ≠ e₂ →
    ∃ w ∈ S, edgeDist G e₁ w ≠ edgeDist G e₂ w

noncomputable def metricDim {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ IsMetricGenerator G S}

noncomputable def edgeMetricDim {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ IsEdgeMetricGenerator G S}

def branchIsPath {V : Type*} (G : SimpleGraph V) (v u : V) : Prop :=
  G.Adj v u ∧ ∀ x : V,
    (∃ p : G.Walk u x, ∀ y ∈ p.support, y ≠ v) →
      ∀ a b c : V, a ≠ v → b ≠ v → c ≠ v →
        G.Adj x a → G.Adj x b → G.Adj x c → a = b ∨ a = c ∨ b = c

noncomputable def legCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun u => branchIsPath G v u)).card

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.IsTree →
    ¬ (∃ n : ℕ, Nonempty (G ≃g SimpleGraph.pathGraph n)) →
    edgeMetricDim G = metricDim G ∧
    edgeMetricDim G =
      ∑ v ∈ Finset.univ.filter (fun v => 1 < legCount G v), (legCount G v - 1)

end Audit.A3322s3
