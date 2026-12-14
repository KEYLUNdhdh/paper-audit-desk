import Mathlib

set_option autoImplicit false

namespace Audit.A3262s7

def IsInternalArrow {VZ AZ : Type} (sZ eZ : AZ → VZ) (S0 : Set VZ) (a : AZ) : Prop :=
  sZ a ∈ S0 ∧ eZ a ∈ S0

def StrictSourceSlice {VZ AZ : Type} (sZ eZ : AZ → VZ) (S0 : Set VZ) (x : VZ) : Prop :=
  (∀ a : AZ, eZ a = x → ¬ IsInternalArrow sZ eZ S0 a) ∧
  (∀ a : AZ, sZ a = x → IsInternalArrow sZ eZ S0 a)

def StrictSinkSlice {VZ AZ : Type} (sZ eZ : AZ → VZ) (S0 : Set VZ) (x : VZ) : Prop :=
  (∀ a : AZ, sZ a = x → ¬ IsInternalArrow sZ eZ S0 a) ∧
  (∀ a : AZ, eZ a = x → IsInternalArrow sZ eZ S0 a)

def StrictSourceTrunc {V A : Type} (s e : A → V) (C : Set A) (x : V) : Prop :=
  (∀ a : A, e a = x → a ∈ C) ∧ (∀ a : A, s a = x → a ∉ C)

def StrictSinkTrunc {V A : Type} (s e : A → V) (C : Set A) (x : V) : Prop :=
  (∀ a : A, s a = x → a ∈ C) ∧ (∀ a : A, e a = x → a ∉ C)

def CutOfSlice {VZ AZ A : Type} (sZ eZ : AZ → VZ) (piA : AZ → A) (S0 : Set VZ) : Set A :=
  {a | ¬ ∃ az : AZ, piA az = a ∧ IsInternalArrow sZ eZ S0 az}

def CutMutPlus {V A : Type} (s e : A → V) (C : Set A) (x : V) : Set A :=
  (C \ {a | e a = x}) ∪ {a | s a = x}

def CutMutMinus {V A : Type} (s e : A → V) (C : Set A) (x : V) : Set A :=
  (C \ {a | s a = x}) ∪ {a | e a = x}

def IsSlicePred {VZ AZ : Type} (tau : Equiv.Perm VZ) (sZ eZ : AZ → VZ) (S0 : Set VZ) : Prop :=
  (∀ v : VZ, ∃! w : VZ, w ∈ S0 ∧ ∃ l : ℤ, (tau ^ l) w = v) ∧
  (∀ a : AZ, sZ a ∈ S0 → eZ a ∈ S0 ∨ tau (eZ a) ∈ S0)

def ConnectedPred {V A : Type} (s e : A → V) : Prop :=
  ∀ x y : V, Relation.ReflTransGen
    (fun u v : V => ∃ a : A, (s a = u ∧ e a = v) ∨ (s a = v ∧ e a = u)) x y

def claim_1 : Prop :=
  ∀ {V A VZ AZ : Type} (s e : A → V) (sZ eZ : AZ → VZ)
    (piV : VZ → V) (piA : AZ → A) (tau : Equiv.Perm VZ)
    (S0 : Set VZ) (x : VZ),
    ConnectedPred s e →
    IsSlicePred tau sZ eZ S0 →
    (∀ vz : VZ, ∀ a : A, s a = piV vz →
      ∃! az : AZ, sZ az = vz ∧ piA az = a) →
    (∀ vz : VZ, ∀ a : A, e a = piV vz →
      ∃! az : AZ, eZ az = vz ∧ piA az = a) →
    x ∈ S0 →
    (((StrictSourceSlice sZ eZ S0 x ↔
        StrictSourceTrunc s e (CutOfSlice sZ eZ piA S0) (piV x)) ∧
       (StrictSinkSlice sZ eZ S0 x ↔
        StrictSinkTrunc s e (CutOfSlice sZ eZ piA S0) (piV x))) ∧
     ((StrictSourceSlice sZ eZ S0 x →
        CutMutPlus s e (CutOfSlice sZ eZ piA S0) (piV x) =
          CutOfSlice sZ eZ piA ((S0 \ {x}) ∪ {tau.symm x})) ∧
      (StrictSinkSlice sZ eZ S0 x →
        CutMutMinus s e (CutOfSlice sZ eZ piA S0) (piV x) =
          CutOfSlice sZ eZ piA ((S0 \ {x}) ∪ {tau x}))))

end Audit.A3262s7
