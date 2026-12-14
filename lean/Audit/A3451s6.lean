import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s6

structure RightMonData (M : Type*) where
  smp : M → M → M
  R : M
  gamma : M → M → M → M
  eta : M → M
  eps : M → M

def claim_1 : Prop :=
  ∀ (M : Type*) (rm : RightMonData M) (E : Type*) (phi : E → M)
    (has_limits : Prop)
    (preserves_finite_limits : Prop)
    (smpz : E → E → E),
    has_limits → preserves_finite_limits →
    ∃ (rmz : RightMonData E)
      (opmonoidal_functor : Prop)
      (unique : Prop),
      opmonoidal_functor ∧ unique

end Audit.A3451s6
