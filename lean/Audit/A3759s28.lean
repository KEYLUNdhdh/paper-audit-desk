import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s28

def LocLe {k : Nat} {F : Type*} [Field F] (C : Set (Fin k → F)) (c : Fin k → F) (r : Nat) : Prop :=
  ∃ R : Set (Fin k → F), R ⊆ C ∧ R.Finite ∧ Set.ncard R ≤ r ∧ c ∈ Submodule.span F R
def LocEq {k : Nat} {F : Type*} [Field F] (C : Set (Fin k → F)) (c : Fin k → F) (r : Nat) : Prop :=
  LocLe C c r ∧ ∀ s : Nat, s < r → ¬ LocLe C c s
def Neigh {k h : Nat} (E : Fin k → Fin h → Prop) (S : Set (Fin k)) (T : Set (Fin h)) : Set (Fin h) :=
  {j | j ∉ T ∧ ∃ i ∈ S, E i j}
def HallCond {k h : Nat} (E : Fin k → Fin h → Prop) (S : Set (Fin k)) (T : Set (Fin h)) : Prop :=
  ∀ S' : Set (Fin k), S' ⊆ S → Set.ncard S' ≤ Set.ncard (Neigh E S' T)
def Correctable {k h : Nat} {F : Type*} [Field F] (c : Fin h → Fin k → F)
    (S : Set (Fin k)) (T : Set (Fin h)) : Prop :=
  ∃ rec : (Fin h → F) → (Fin k → F), ∀ x : Fin k → F, ∀ i ∈ S,
    rec (fun j => ∑ t : Fin k, c j t * x t) i = x i
def IsGenPyramid {k h : Nat} {F : Type*} [Field F] (E : Fin k → Fin h → Prop)
    (cvec : Fin h → Fin k → F) : Prop :=
  ∀ S : Set (Fin k), ∀ T : Set (Fin h), HallCond E S T → Correctable cvec S T
def claim_1 : Prop :=
  ∀ (k h : Nat) (F : Type*) [Field F] (E : Fin k → Fin h → Prop)
    (cvec : Fin h → Fin k → F) (C : Set (Fin k → F)),
    (∀ j : Fin h, {i : Fin k | cvec j i ≠ 0} = {i : Fin k | E i j}) →
    IsGenPyramid E cvec →
    ∀ j : Fin h, LocEq C (cvec j) (Set.ncard {i : Fin k | E i j})

end Audit.A3759s28
