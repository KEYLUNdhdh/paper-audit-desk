import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s5

structure RightMonData (M : Type*) where
  smp : M → M → M
  R : M
  gamma : M → M → M → M
  eta : M → M
  eps : M → M

def claim_1 : Prop :=
  ∀ (M : Type*) (rm : RightMonData M) (E : Type*) (phi : E → M)
    (has_colimits : Prop)
    (preserves_finite_colimits : Prop)
    (smpq : E → E → E),
    has_colimits → preserves_finite_colimits →
    ∃ (rmq : RightMonData E)
      (right_monoidal_functor : Prop)
      (unique : Prop),
      right_monoidal_functor ∧ unique

end Audit.A3451s5
