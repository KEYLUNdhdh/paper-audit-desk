import Mathlib

set_option autoImplicit false

namespace Audit.A3304s3

def binomial (n k : Nat) : Nat :=
  n.choose k

def lowerLayers (n m : Nat) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun A => A.card ≤ m)

def isUDense (n m : Nat) (eps : Real)
    (U : Finset (Finset (Fin n))) : Prop :=
  (∀ A : Finset (Fin n), A ∈ U → A.card ≤ m) ∧
  ∀ i : Nat, i ≤ m →
    (U.filter (fun A => A.card = i)).card ≥
      ((1 - eps) * (binomial n i) : Real)

def isDDense (n m : Nat) (eps : Real)
    (D : Finset (Finset (Fin n))) : Prop :=
  (∀ A : Finset (Fin n), A ∈ D → A.card ≤ m) ∧
  ∀ i : Nat, i ≤ m →
    (D.filter (fun A => A.card = i)).card ≥
      ((1 - eps) * (binomial n i) : Real)

def containsQPlus (n m : Nat)
    (U : Finset (Finset (Fin n))) : Prop :=
  ∃ f : Finset (Fin m) → Finset (Fin n),
    Function.Injective f ∧
    (∀ A : Finset (Fin m), f A ∈ U) ∧
    ∀ A B : Finset (Fin m),
      (A ⊆ B ↔ f A ⊆ f B)

def containsQMinus (n m : Nat)
    (D : Finset (Finset (Fin n))) : Prop :=
  ∃ f : Finset (Fin m) → Finset (Fin n),
    Function.Injective f ∧
    (∀ A : Finset (Fin m), f A ∈ D) ∧
    ∀ A B : Finset (Fin m),
      (A ⊆ B ↔ f B ⊆ f A)

def claim_1 : Prop :=
  ∀ m : Nat,
    ∃ eps : Real, 0 < eps ∧
      ∀ n : Nat, 2 * m ≤ n →
        ∀ U : Finset (Finset (Fin n)),
          isUDense n m eps U → containsQPlus n m U ∧
        ∀ D : Finset (Finset (Fin n)),
          isDDense n m eps D → containsQMinus n m D

end Audit.A3304s3
