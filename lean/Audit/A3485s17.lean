import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s17

def claim_1 : Prop :=
  ∀ (n δ d : ℕ) (r : ℤ),
    δ ∣ n → d ∣ n →
    Int.gcd r (↑d) = 1 →
    ((∃ j : ℤ, (↑δ) * j ≡ r [ZMOD ↑d]) ↔ (↑(Nat.gcd δ d) ∣ r) ∧ Nat.gcd δ d = 1)

end Audit.A3485s17
