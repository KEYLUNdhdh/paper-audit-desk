import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s3

def claim_1 : Prop := ∀ (S2 : ℕ → ℕ → ℂ → ℂ) (y1 : ℕ → ℕ → ℂ → ℂ) (n k : ℕ) (lam : ℂ), S2 n k (lam ^ 2) = (Nat.factorial k : ℂ) / (2 : ℂ) ^ n * ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * S2 l k lam * y1 (n - l) k lam

end Audit.A3064s3
