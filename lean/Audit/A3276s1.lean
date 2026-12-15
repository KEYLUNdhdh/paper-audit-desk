import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3276s1

def GraphObj : Type := Σ m : Nat, SimpleGraph (Fin m)

def ClosedNbhd {α : Type} (G : SimpleGraph α) (S : Finset α) (u : α) : Prop :=
  u ∈ S ∨ ∃ v ∈ S, G.Adj u v

def ContainsMember {α : Type} (G : SimpleGraph α) (S : Finset α) (F : Set GraphObj) : Prop :=
  ∃ m : Nat, ∃ H : SimpleGraph (Fin m), (⟨m, H⟩ : GraphObj) ∈ F ∧ m ≠ 0 ∧
    ∃ f : Fin m → α, Function.Injective f ∧ (∀ x, ¬ ClosedNbhd G S (f x)) ∧
      ∀ x y, H.Adj x y → G.Adj (f x) (f y)

def IsIsolating {α : Type} (G : SimpleGraph α) (F : Set GraphObj) (S : Finset α) : Prop :=
  ¬ ContainsMember G S F

noncomputable def IsolationNumber {α : Type} [Fintype α] (G : SimpleGraph α) (F : Set GraphObj) : Nat :=
  sInf {k : Nat | ∃ S : Finset α, IsIsolating G F S ∧ S.card = k}

def claim_1 : Prop :=
  ∀ (n : Nat) (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = n →
    ∀ (G : SimpleGraph α) (F F' : Set GraphObj), F' ⊆ F →
      IsolationNumber G F' ≤ IsolationNumber G F

end Audit.A3276s1
