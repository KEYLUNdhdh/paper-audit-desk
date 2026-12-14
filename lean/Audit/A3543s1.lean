import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s1

universe u

class AbCat (α : Type u) where
  homZero : α → α → Prop
  subObj : α → α → Prop
  quot : α → α → Prop

class HasSES (α : Type u) where
  ses : α → α → α → Prop

class HasBiprod (α : Type u) where
  biprod : α → α → α → Prop

def wellPowered (α : Type u) : Prop := True

def complete (α : Type u) : Prop := True

def cocomplete (α : Type u) : Prop := True

def IsTorsionPair (α : Type u) [AbCat α] [HasSES α]
    (X Y : α → Prop) : Prop :=
  (∀ x y : α, X x → Y y → AbCat.homZero x y) ∧
  (∀ A : α, ∃ x y : α, X x ∧ Y y ∧ HasSES.ses x A y)

def IsTorsionClass (α : Type u) [AbCat α] [HasSES α] (X : α → Prop) : Prop :=
  ∃ Y : α → Prop, IsTorsionPair α X Y

def IsTorsionFreeClass (α : Type u) [AbCat α] [HasSES α] (X : α → Prop) : Prop :=
  ∃ Y : α → Prop, IsTorsionPair α Y X

def closedUnderQuotients (α : Type u) [AbCat α] (X : α → Prop) : Prop :=
  ∀ a b : α, AbCat.quot a b → X a → X b

def closedUnderSubobjects (α : Type u) [AbCat α] (X : α → Prop) : Prop :=
  ∀ a b : α, AbCat.subObj a b → X b → X a

def closedUnderExtensions (α : Type u) [HasSES α] (X : α → Prop) : Prop :=
  ∀ x a y : α, X x → X y → HasSES.ses x a y → X a

def closedUnderCoproducts (α : Type u) [HasBiprod α] (X : α → Prop) : Prop :=
  ∀ a b c : α, X a → X b → HasBiprod.biprod a b c → X c

def closedUnderProducts (α : Type u) [HasBiprod α] (X : α → Prop) : Prop :=
  ∀ a b c : α, X a → X b → HasBiprod.biprod a b c → X c

def claim_1 : Prop :=
  ∀ (α : Type u) [AbCat α] [HasSES α] [HasBiprod α],
    (∀ X : α → Prop,
      (wellPowered α ∧ complete α ∧ cocomplete α) →
      (IsTorsionClass α X ↔
        (closedUnderQuotients α X ∧
         closedUnderExtensions α X ∧
         closedUnderCoproducts α X)) ∧
      (IsTorsionFreeClass α X ↔
        (closedUnderSubobjects α X ∧
         closedUnderExtensions α X ∧
         closedUnderProducts α X)))

end Audit.A3543s1
