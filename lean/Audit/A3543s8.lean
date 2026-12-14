import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s8

structure AbelianCategory where
  Obj : Type
  Hom : Obj → Obj → Type
  zero : Obj
  zeroHom : Obj → Obj → Type
  isAbelian : Prop

def FullSubcategory (A : AbelianCategory) : Type :=
  A.Obj → Prop

structure TorsionPair (A : AbelianCategory) where
  X : FullSubcategory A
  Y : FullSubcategory A
  isTorsionPair : Prop

structure TTFTriple (A : AbelianCategory) where
  X : FullSubcategory A
  Y : FullSubcategory A
  Z : FullSubcategory A
  firstPair : TorsionPair A
  secondPair : TorsionPair A

structure StrongTTFTriple (A : AbelianCategory) where
  triple : TTFTriple A
  firstIsStronglyCohereditary : Prop
  secondIsStronglyHereditary : Prop

structure BilocalisingTTFClass (A : AbelianCategory) where
  Y : FullSubcategory A
  isTTFClass : Prop
  isBilocalising : Prop

structure BilocalisingSerreSubcategory (A : AbelianCategory) where
  Y : FullSubcategory A
  isSerre : Prop
  isBilocalising : Prop

structure RecollectionClass (A : AbelianCategory) where
  B : AbelianCategory
  C : AbelianCategory
  isRecollement : Prop
  isEquivalenceInvariant : Prop

def claim_1 : Prop :=
  ∀ A : AbelianCategory,
    Nonempty (RecollectionClass A ≃ StrongTTFTriple A) ∧
    Nonempty (RecollectionClass A ≃ BilocalisingTTFClass A) ∧
    Nonempty (RecollectionClass A ≃ BilocalisingSerreSubcategory A) ∧
    Nonempty (StrongTTFTriple A ≃ BilocalisingTTFClass A) ∧
    Nonempty (StrongTTFTriple A ≃ BilocalisingSerreSubcategory A) ∧
    Nonempty (BilocalisingTTFClass A ≃ BilocalisingSerreSubcategory A)

end Audit.A3543s8
