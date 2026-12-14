import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s23

def Neigh {k h : Nat} (E : Fin k → Fin h → Prop) (S : Set (Fin k)) (T : Set (Fin h)) : Set (Fin h) :=
  {j | j ∉ T ∧ ∃ i ∈ S, E i j}
def HallCond {k h : Nat} (E : Fin k → Fin h → Prop) (S : Set (Fin k)) (T : Set (Fin h)) : Prop :=
  ∀ S' : Set (Fin k), S' ⊆ S → Set.ncard S' ≤ Set.ncard (Neigh E S' T)
def MatchingExists {k h : Nat} (E : Fin k → Fin h → Prop) (S : Set (Fin k)) (T : Set (Fin h)) : Prop :=
  ∃ f : Fin k → Fin h, Set.InjOn f S ∧ ∀ i ∈ S, E i (f i) ∧ f i ∉ T
def Correctable {k h : Nat} {F : Type*} [Field F] (c : Fin h → Fin k → F)
    (S : Set (Fin k)) (T : Set (Fin h)) : Prop :=
  ∃ rec : (Fin h → F) → (Fin k → F), ∀ x : Fin k → F, ∀ i ∈ S,
    rec (fun j => ∑ t : Fin k, c j t * x t) i = x i
def claim_1 : Prop :=
  ∀ (k h : Nat) (F : Type*) [Field F] (E : Fin k → Fin h → Prop)
    (cvec : Fin h → Fin k → F) (S : Set (Fin k)) (T : Set (Fin h)),
    (∀ S' : Set (Fin k), S' ⊆ S →
      Set.ncard (Neigh E S' T) ≥ Set.ncard S') →
    Correctable cvec S T →
    (∃ rec : (Fin h → F) → (Fin k → F), ∀ x : Fin k → F, ∀ i ∈ S,
      rec (fun j => ∑ t : Fin k, cvec j t * x t) i = x i) ∧
    (HallCond E S T ↔ MatchingExists E S T)

end Audit.A3759s23
