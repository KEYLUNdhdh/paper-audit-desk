import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s9

structure BohrSpace where
  A_N : Type
  q : Nat
  n : Nat
  zero : A_N
  carrier : Set A_N
  scalar_mul : A_N → A_N → A_N
  dilation : A_N → Set A_N → Set A_N
  rank : Set A_N → Nat
  bohr_space : Set A_N → Prop
  carrier_is_bohr : bohr_space carrier
  dilation_eq : ∀ c B,
    dilation c B = {x | ∃ b ∈ B, x = scalar_mul c b}

def claim_1 : Prop :=
  ∀ (S : BohrSpace) (c : S.A_N),
    c ≠ S.zero →
      S.bohr_space (S.dilation c S.carrier) ∧
        S.rank (S.dilation c S.carrier) = S.rank S.carrier

end Audit.A3491s9
