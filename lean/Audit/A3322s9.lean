import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s9

noncomputable def edgeDist {V : Type} (G : SimpleGraph V) (v : V) (e : Sym2 V) : ℕ :=
  min (G.dist v e.out.1) (G.dist v e.out.2)

def isMetricGenerator {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x y : V, x ≠ y → ∃ v ∈ S, G.dist v x ≠ G.dist v y

def isEdgeMetricGenerator {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ e1 e2 : {e : Sym2 V // e ∈ G.edgeSet}, e1 ≠ e2 →
    ∃ v ∈ S, edgeDist G v e1.1 ≠ edgeDist G v e2.1

noncomputable def metricDim {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, isMetricGenerator G S ∧ Nat.card S = k}

noncomputable def edgeMetricDim {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, isEdgeMetricGenerator G S ∧ Nat.card S = k}

def claim_1 : Prop :=
  ∀ r t n : ℕ, 2 ≤ r → r ≤ t → t ≤ 2 * r → 2 * r ≤ n - 2 →
    ∃ (V : Type) (G : SimpleGraph V),
      G.Connected ∧ Nat.card V = n ∧ metricDim G = r ∧ edgeMetricDim G = t

end Audit.A3322s9
