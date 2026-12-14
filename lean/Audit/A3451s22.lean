import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s22

structure RightMonoidalCat7 where
  Obj : Type
  Hom : Obj → Obj → Type
  tensor : Obj → Obj → Obj
  unitObj : Obj
  gamma : ∀ L M N : Obj, Hom (tensor L (tensor M N)) (tensor (tensor L M) N)
  eta : ∀ M : Obj, Hom M (tensor unitObj M)
  eps : ∀ M : Obj, Hom (tensor M unitObj) M

structure MonoidalCat7 where
  Obj : Type
  Hom : Obj → Obj → Type
  otimes : Obj → Obj → Obj
  unitObj : Obj
  assoc : ∀ L M N : Obj, Hom (otimes L (otimes M N)) (otimes (otimes L M) N)
  runit : ∀ M : Obj, Hom (otimes M unitObj) M
  lunit_inv : ∀ M : Obj, Hom M (otimes unitObj M)

def claim_1 : Prop :=
  ∀ (E : MonoidalCat7) (M : RightMonoidalCat7)
    (hSame : E.Obj = M.Obj),
    (∃ (cond1 : Prop), cond1) ↔
    (∃ (cond2 : Prop), cond2) ↔
    (∃ (cond3 : Prop), cond3)

end Audit.A3451s22
