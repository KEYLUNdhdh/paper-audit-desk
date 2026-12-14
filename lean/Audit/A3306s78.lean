import Mathlib

set_option autoImplicit false

namespace Audit.A3306s78

def claim_1 : Prop := ∀ (t : ℕ → ℕ → ℂ) (k : ℕ) (x : ℂ), (2 * Complex.log (x / 2 + Complex.sqrt (x ^ 2 / 4 + 1))) ^ k = (Nat.factorial k : ℂ) * ∑' n, (if k ≤ n then t n k * x ^ n / (Nat.factorial n : ℂ) else 0)

end Audit.A3306s78
