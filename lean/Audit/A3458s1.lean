import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3458s1

structure FusionCat where
  Obj : Type
  tensor : Obj → Obj → Obj
  unit : Obj
  dual : Obj → Obj
  iso : Obj → Obj → Prop
  fpdim : Obj → ℝ

def claim_1 : Prop :=
  ∀ (C : FusionCat), ∀ (V : C.Obj),
    C.fpdim V = 1 ↔ C.iso (C.tensor V (C.dual V)) C.unit

end Audit.A3458s1
