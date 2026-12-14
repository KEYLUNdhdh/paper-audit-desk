import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s17

noncomputable def edgeDist {V : Type} (G : SimpleGraph V) (v : V) (e : Sym2 V) : ℕ :=
  sInf {k : ℕ | ∃ a b : V, e = Sym2.mk a b ∧ k = min (G.dist v a) (G.dist v b)}

def IsEdgeMetricGenerator {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e₁ e₂ : Sym2 V, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    ∃ s ∈ S, edgeDist G s e₁ ≠ edgeDist G s e₂

noncomputable def edim {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsEdgeMetricGenerator G S}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.Connected →
    ∀ n : ℕ, Fintype.card V = n → edim G = n - 1 →
    ∀ u v : V, u ≠ v → (G.neighborSet u ∩ G.neighborSet v).Nonempty

end Audit.A3322s17
