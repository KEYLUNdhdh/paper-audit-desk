import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s24

def claim_1 : Prop := ∀ (En : ℕ → ℕ → ℂ → ℂ) (y1 : ℕ → ℕ → ℂ → ℂ) (n k : ℕ) (lam : ℂ), En n k lam = (Nat.factorial k : ℂ) * (2 : ℂ) ^ (-(k : ℤ)) * y1 n k lam

end Audit.A3064s24
