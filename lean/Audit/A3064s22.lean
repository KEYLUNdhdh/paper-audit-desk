import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s22

def claim_1 : Prop := ∀ (y1 : ℕ → ℕ → ℂ) (Exp : ℂ → ℂ) (S : ℕ → ℂ → ℂ) (n r : ℕ), 2 ≤ n → 0 < r → 1 < r → y1 r n = (2 : ℂ) ^ n / (Nat.factorial n : ℂ) * (Exp (S n (1 / 2))) ^ r

end Audit.A3064s22
