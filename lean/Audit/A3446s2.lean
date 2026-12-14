import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3446s2

def claim_1 : Prop := ∀ a b c : ℕ, a ≥ 1 → b ≥ 1 → c ≥ 1 → max a b ≤ c → c ≤ a + b → Nat.choose a 3 + Nat.choose b 3 ≤ Nat.choose c 3 + Nat.choose (a + b - c) 3

end Audit.A3446s2
