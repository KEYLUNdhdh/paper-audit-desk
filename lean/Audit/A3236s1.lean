import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3236s1

structure MonoidalCategory where
  Obj : Type
  Tensor : Obj → Obj → Obj
  Unit : Obj
  Rigid : Obj → Prop
  Dual : Obj → Obj

def claim_1 : Prop :=
  ∀ (C : MonoidalCategory) (M N : C.Obj),
    C.Rigid M →
    C.Rigid N →
    C.Rigid (C.Tensor M N) ∧
      C.Dual (C.Tensor M N) = C.Tensor (C.Dual N) (C.Dual M)

end Audit.A3236s1
