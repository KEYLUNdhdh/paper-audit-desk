import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3887s1

def claim_1 : Prop := ∀ a b : ℕ, a ≥ b → b ≥ 1 → Nat.choose a 3 + Nat.choose b 3 ≤ Nat.choose (a + 1) 3 + Nat.choose (b - 1) 3

end Audit.A3887s1
