import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s14

def prismAdj {V : Type} (G : SimpleGraph V) (a b : V × Bool) : Prop :=
  (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.2 = b.2 ∧ G.Adj a.1 b.1)

def isEdgeX {V : Type} (G : SimpleGraph V) (X Y : Set (V × Bool))
    (E : Finset {a // a ∈ X}) : Prop :=
  ∃ w, w ∈ Y ∧ ∀ a : {a // a ∈ X}, a ∈ E ↔ prismAdj G w a.1

def isEdgeY {V : Type} (G : SimpleGraph V) (X Y : Set (V × Bool))
    (E : Finset {a // a ∈ Y}) : Prop :=
  ∃ w, w ∈ X ∧ ∀ a : {a // a ∈ Y}, a ∈ E ↔ prismAdj G w a.1

def claim_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V),
    G.Connected →
    2 ≤ Fintype.card V →
    G.IsBipartite →
    ∀ X Y : Set (V × Bool),
      (∀ a, a ∈ X ∨ a ∈ Y) →
      (∀ a, a ∈ X → a ∉ Y) →
      (∀ a b, prismAdj G a b → (a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X)) →
      ∃ f : {a // a ∈ X} ≃ {a // a ∈ Y},
        ∀ E : Finset {a // a ∈ X},
          isEdgeX G X Y E ↔ isEdgeY G X Y (E.image f)

end Audit.A3461s14
