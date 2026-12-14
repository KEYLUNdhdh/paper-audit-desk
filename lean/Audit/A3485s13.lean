import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s13

def claim_1 : Prop :=
  ∀ (n : ℕ) (χ : DirichletCharacter ℂ n) (a : ℤ),
    Nat.gcd (Int.natAbs a) n > 1 → χ (a : ZMod n) = 0

end Audit.A3485s13
