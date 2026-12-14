import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s1

def isIndepSet (V : Type*) (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬G.Adj a b

def isIndepFrom (V : Type*) (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b

def isBipartiteInduced (V : Type*) (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ (W₁ W₂ : Set V),
    W₁ ∪ W₂ = (A ∪ B : Set V) ∧
    Disjoint W₁ W₂ ∧
    (∀ a ∈ W₁, ∀ b ∈ W₁, a ≠ b → ¬G.Adj a b) ∧
    (∀ a ∈ W₂, ∀ b ∈ W₂, a ≠ b → ¬G.Adj a b)

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
    ∃ (e : {p : Finset V × Finset V // isIndepSet V G p.1 ∧ isIndepSet V G p.2} ≃
           {p : Finset V × Finset V // isIndepFrom V G p.1 p.2 ∧ isBipartiteInduced V G p.1 p.2}),
      ∀ p, p.val.1.card + p.val.2.card = (e p).val.1.card + (e p).val.2.card

end Audit.A3613s1
