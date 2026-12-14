import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s2

def IndepPred (V : Type) (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v
def IndepFromPred (V : Type) (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b
def HasBipPred (V : Type) (G : SimpleGraph V) (W : Set V) : Prop :=
  ∃ W₁ W₂ : Set V, W₁ ∪ W₂ = W ∧ Disjoint W₁ W₂ ∧
    IndepPred V G W₁ ∧ IndepPred V G W₂
def IsJPred (V : Type) (G : SimpleGraph V) (p : Set V × Set V) : Prop :=
  IndepFromPred V G p.1 p.2 ∧ HasBipPred V G (p.1 ∪ p.2)
def IsKPred (V : Type) (G : SimpleGraph V) (p : Set V × Set V) : Prop :=
  HasBipPred V G (p.1 ∪ p.2)
def IsIPairPred (V : Type) (G : SimpleGraph V) (p : Set V × Set V) : Prop :=
  IndepPred V G p.1 ∧ IndepPred V G p.2
def claim_1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V),
    (∀ p : Set V × Set V, IsIPairPred V G p → IsKPred V G p) ∧
    (∀ p : Set V × Set V, IsJPred V G p → IsKPred V G p) ∧
    ∃ choice : Set V → Set V × Set V,
      (∀ W : Set V, HasBipPred V G W →
        (choice W).1 ∪ (choice W).2 = W ∧ Disjoint (choice W).1 (choice W).2 ∧
          IndepPred V G (choice W).1 ∧ IndepPred V G (choice W).2) ∧
      ∃ f : (Set V × Set V) → (Set V × Set V),
        (∀ p : Set V × Set V,
          f p = ((p.1 ∩ (choice (p.1 ∪ p.2)).1) ∪ (p.2 ∩ (choice (p.1 ∪ p.2)).2),
            (p.1 ∩ (choice (p.1 ∪ p.2)).2) ∪ (p.2 ∩ (choice (p.1 ∪ p.2)).1))) ∧
        (∀ p : Set V × Set V, IsKPred V G p →
          IsKPred V G (f p) ∧ f (f p) = p ∧
            (f p).1.ncard + (f p).2.ncard = p.1.ncard + p.2.ncard) ∧
        (∀ p : Set V × Set V, IsIPairPred V G p ↔ IsJPred V G (f p)) ∧
        (∀ p : Set V × Set V, IsJPred V G p ↔ IsIPairPred V G (f p))

end Audit.A3613s2
