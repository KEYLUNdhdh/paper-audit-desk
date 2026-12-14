import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s20

def claim_1 : Prop :=
  ∀ N : ℕ,
    (Even N →
      Fintype.card (DihedralGroup 4) = 8 ∧
      (∃ a b : DihedralGroup 4, a * b ≠ b * a) ∧
      Nonempty (DihedralGroup 4 ≃* DihedralGroup 4)) ∧
    (Odd N →
      Fintype.card (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) = 8 ∧
      (∀ a b : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2), a * b = b * a) ∧
      (∀ g : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2), g ^ 2 = 1))

end Audit.A3489s20
