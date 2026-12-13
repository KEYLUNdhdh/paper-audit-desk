import Mathlib

set_option autoImplicit false

namespace Audit.A3054s4

def HasCliqueOn {V : Type*} (G : SimpleGraph V) (s : Finset V) (t : Finset V) : Prop :=
  t ⊆ s ∧ G.IsClique (↑t : Set V) ∧ t.card ≤ s.card

def ColorableOn {V : Type*} (G : SimpleGraph V) (s : Finset V) (m : ℕ) : Prop :=
  ∃ c : {x : V // x ∈ s} → Fin m,
    ∀ u v : {x : V // x ∈ s}, G.Adj u.1 v.1 → c u ≠ c v

def IsPerfectInduced {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∃ m : ℕ,
    ColorableOn G s m ∧
    (∃ t : Finset V, t ⊆ s ∧ G.IsClique (↑t : Set V) ∧ t.card = m) ∧
    ∀ t : Finset V, t ⊆ s → G.IsClique (↑t : Set V) → t.card ≤ m

def IsGoodFunction {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℝ) : Prop :=
  (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧
    ∀ s : Finset V, IsPerfectInduced G s → ∑ v ∈ s, f v ≤ 1

def IsAlphaNarrow {V : Type*} [Fintype V] (α : ℝ) (G : SimpleGraph V) : Prop :=
  ∀ f : V → ℝ, IsGoodFunction G f → ∑ v, (f v) ^ α ≤ 1

def SubstAdj {V1 V2 : Type*} (H1 : SimpleGraph V1) (H2 : SimpleGraph V2) (v : V1) :
    ({x : V1 // x ≠ v} ⊕ V2) → ({x : V1 // x ≠ v} ⊕ V2) → Prop
  | Sum.inl x, Sum.inl y => H1.Adj x.1 y.1
  | Sum.inr x, Sum.inr y => H2.Adj x y
  | Sum.inl x, Sum.inr _ => H1.Adj x.1 v
  | Sum.inr _, Sum.inl y => H1.Adj v y.1

def ObtainedBySubstitution {V1 V2 VH : Type*} [Fintype V1] [Fintype V2]
    (H1 : SimpleGraph V1) (H2 : SimpleGraph V2) (H : SimpleGraph VH) : Prop :=
  2 ≤ Fintype.card V1 ∧ 2 ≤ Fintype.card V2 ∧
    ∃ v : V1, ∃ e : VH ≃ ({x : V1 // x ≠ v} ⊕ V2),
      ∀ a b, H.Adj a b ↔ SubstAdj H1 H2 v (e a) (e b)

def claim_1 : Prop :=
  ∀ (α : ℝ), 1 ≤ α →
    ∀ {V1 V2 VH : Type*} [Fintype V1] [Fintype V2] [Fintype VH]
      (H1 : SimpleGraph V1) (H2 : SimpleGraph V2) (H : SimpleGraph VH),
      IsAlphaNarrow α H1 → IsAlphaNarrow α H2 →
      ObtainedBySubstitution H1 H2 H → IsAlphaNarrow α H

end Audit.A3054s4
