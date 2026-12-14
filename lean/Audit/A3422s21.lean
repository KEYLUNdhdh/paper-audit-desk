import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s21

def preservesOp {D : Type*} {k n : Nat} (f : (Fin n -> D) -> D)
    (R : Set (Fin k -> D)) : Prop :=
  ∀ rows : Fin n -> (Fin k -> D), (∀ i, rows i ∈ R) ->
    (fun j => f (fun i => rows i j)) ∈ R

def polClone {D : Type*} (ΔR : ∀ k : Nat, Set (Fin k -> D)) :
    ∀ n : Nat, Set ((Fin n -> D) -> D) :=
  fun n => {f | ∀ k : Nat, preservesOp f (ΔR k)}

def isClosedClone {D : Type*} (C : ∀ n : Nat, Set ((Fin n -> D) -> D)) : Prop :=
  (∀ (n : Nat) (i : Fin n), (fun x : Fin n -> D => x i) ∈ C n) ∧
  (∀ (m n : Nat) (f : (Fin m -> D) -> D), f ∈ C m ->
    ∀ g : Fin m -> ((Fin n -> D) -> D), (∀ i, g i ∈ C n) ->
      (fun x : Fin n -> D => f (fun i => g i x)) ∈ C n) ∧
  (∀ (n : Nat) (g : (Fin n -> D) -> D),
    (∀ X : Set (Fin n -> D), X.Finite -> ∃ h ∈ C n, ∀ x ∈ X, h x = g x) ->
      g ∈ C n)

def smallestClosedClone {D : Type*} (F : ∀ n : Nat, Set ((Fin n -> D) -> D)) :
    ∀ n : Nat, Set ((Fin n -> D) -> D) :=
  fun n => {f | ∀ S : ∀ k : Nat, Set ((Fin k -> D) -> D),
    (∀ k : Nat, F k ⊆ S k) -> isClosedClone S -> f ∈ S n}

def claim_1 : Prop :=
  ∀ (D : Type*) (ΔR : ∀ k : Nat, Set (Fin k -> D))
    (R : ∀ k : Nat, Set (Fin k -> D))
    (F : ∀ n : Nat, Set ((Fin n -> D) -> D)),
    (∀ (n : Nat) (f : (Fin n -> D) -> D), f ∈ F n ->
      ∀ k : Nat, preservesOp f (R k)) ->
    (∀ (n : Nat) (i : Fin n), (fun x : Fin n -> D => x i) ∈ polClone ΔR n) ∧
    (∀ (m n : Nat) (f : (Fin m -> D) -> D), f ∈ polClone ΔR m ->
      ∀ g : Fin m -> ((Fin n -> D) -> D), (∀ i, g i ∈ polClone ΔR n) ->
        (fun x : Fin n -> D => f (fun i => g i x)) ∈ polClone ΔR n) ∧
    isClosedClone (polClone ΔR) ∧
    (∀ (n : Nat) (f : (Fin n -> D) -> D), f ∈ smallestClosedClone F n ->
      ∀ k : Nat, preservesOp f (R k))

end Audit.A3422s21
