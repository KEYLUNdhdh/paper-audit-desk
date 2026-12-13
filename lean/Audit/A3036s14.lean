import Mathlib

set_option autoImplicit false

namespace Audit.A3036s14

def TriangAdj {V : Type*} (G : SimpleGraph V) (x y : V ⊕ ↥G.edgeSet) : Prop :=
  (∃ a b : V, x = Sum.inl a ∧ y = Sum.inl b ∧ G.Adj a b) ∨
  (∃ (a : V) (e : ↥G.edgeSet), x = Sum.inl a ∧ y = Sum.inr e ∧ a ∈ e.1) ∨
  (∃ (b : V) (e : ↥G.edgeSet), x = Sum.inr e ∧ y = Sum.inl b ∧ b ∈ e.1)

def claim_1 : Prop :=
  ∀ {V : Type*} (G : SimpleGraph V), G.Connected →
    (∀ e : ↥G.edgeSet, ∀ a b : V, a ∈ e.1 → b ∈ e.1 →
      TriangAdj G (Sum.inr e) (Sum.inl a) ∧
      TriangAdj G (Sum.inr e) (Sum.inl b)) ∧
    (∀ x y : V ⊕ ↥G.edgeSet, TriangAdj G x y ↔
      (∃ a b : V, x = Sum.inl a ∧ y = Sum.inl b ∧ G.Adj a b) ∨
      (∃ (a : V) (e : ↥G.edgeSet), x = Sum.inl a ∧ y = Sum.inr e ∧ a ∈ e.1) ∨
      (∃ (b : V) (e : ↥G.edgeSet), x = Sum.inr e ∧ y = Sum.inl b ∧ b ∈ e.1))

end Audit.A3036s14
