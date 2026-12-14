import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3049s1

structure RootDatum where
  n : Nat
  Aext : Matrix (Fin n) (Fin n) ℚ
  det_ne : Aext.det ≠ 0
  P : Type
  Pvee : Type
  pairingPP : P → P → ℚ
  pairingPPvee : P → Pvee → ℚ

def claim_1 : Prop :=
  ∀ D : RootDatum,
    (∀ x y : D.P, ∃ z : ℤ, (D.Aext.det⁻¹ * D.pairingPP x y) = (z : ℚ)) ∧
    (∀ x : D.P, ∀ y : D.Pvee, ∃ z : ℤ, (D.Aext.det⁻¹ * D.pairingPPvee x y) = (z : ℚ))

end Audit.A3049s1
