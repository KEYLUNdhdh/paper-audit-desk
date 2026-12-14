import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s12

structure Claim6Assumptions where
  E : Type
  G : Type
  E_is_category : Prop
  G_is_lax_comonad : Prop
  one_is_category : Prop
  identity_comonad : Prop

structure Claim6Conclusion where
  emilenberg_moore_category : Type
  lax_comonad_hom_category : Type
  identification : Prop

def claim_1 : Prop :=
  Claim6Assumptions →
    Nonempty Claim6Conclusion

end Audit.A3451s12
