import Mathlib

set_option autoImplicit false

namespace Audit.A3306s75

def claim_1 : Prop := ∀ (T : ℕ → ℕ → ℂ) (k : ℕ) (x : ℂ), (Complex.exp (x / 2) - Complex.exp (-x / 2)) ^ k = (Nat.factorial k : ℂ) * ∑' n, (if k ≤ n then T n k * x ^ n / (Nat.factorial n : ℂ) else 0)

end Audit.A3306s75
