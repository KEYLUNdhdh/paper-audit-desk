import Mathlib

set_option autoImplicit false

namespace Audit.A3322s9

noncomputable def edgeDist {V : Type} (G : SimpleGraph V) (v : V) (e : Sym2 V) : ℕ :=
  min (G.dist v e.out.1) (G.dist v e.out.2)

def MetricGen {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x y : V, x ≠ y → ∃ s ∈ S, G.dist s x ≠ G.dist s y

def EdgeMetricGen {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ e₁ e₂ : Sym2 V, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    ∃ s ∈ S, edgeDist G s e₁ ≠ edgeDist G s e₂

def DimEq {V : Type} (G : SimpleGraph V) (r : ℕ) : Prop :=
  (∃ S : Set V, MetricGen G S ∧ Nat.card ↥S = r) ∧
    ∀ S : Set V, MetricGen G S → r ≤ Nat.card ↥S

def EdimEq {V : Type} (G : SimpleGraph V) (t : ℕ) : Prop :=
  (∃ S : Set V, EdgeMetricGen G S ∧ Nat.card ↥S = t) ∧
    ∀ S : Set V, EdgeMetricGen G S → t ≤ Nat.card ↥S

def claim_1 : Prop :=
  ∀ r t n : ℕ, 2 ≤ r → r ≤ t → t ≤ 2 * r → 2 * r ≤ n - 2 →
    ∃ (V : Type) (G : SimpleGraph V),
      Nonempty V ∧ G.Preconnected ∧ Nat.card V = n ∧ DimEq G r ∧ EdimEq G t

end Audit.A3322s9
