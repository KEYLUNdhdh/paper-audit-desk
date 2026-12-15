import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s1

def claim_1 : Prop := ∀ (y1 : ℕ → ℕ → ℂ → ℂ) (n k : ℕ) (lam : ℂ), 0 < n → y1 n k lam = (1 / (Nat.factorial k : ℂ)) * ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (j : ℂ) ^ n * lam ^ j

end Audit.A3064s1
