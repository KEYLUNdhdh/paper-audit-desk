import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s15

structure Claim7Assumptions where
  E : Type
  M : Type
  N : Type
  ON : Type
  OM : Type
  right_monoidal_structure : Prop
  monad_structure : Prop
  O0 : Type
  natural_transformation : Prop
  opmon1 : Prop
  opmon2 : Prop
  opmon3 : Prop
  opmon4 : Prop
  opmon5 : Prop
  opmon6 : Prop
  opmon7 : Prop

structure Claim7Data where
  h : Prop
  O0 : Type
  H0 : Prop
  H1 : Prop
  H2 : Prop
  H3 : Prop
  H4 : Prop
  H5 : Prop
  H6 : Prop

structure Claim7Conclusion where
  forward : Claim7Data
  backward : Claim7Data
  inverse_forward : Prop
  inverse_backward : Prop
  bijection : Prop

def claim_1 : Prop :=
  Claim7Assumptions →
    Nonempty Claim7Conclusion

end Audit.A3451s15
