import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s6

def claim_1 : Prop := ∀ (y1 : ℕ → ℕ → ℂ → ℂ) (n k : ℕ) (lam : ℂ), 0 < k → y1 (n + 1) k lam = (k : ℂ) * y1 n k lam - y1 n (k - 1) lam

end Audit.A3064s6
