import Mathlib

set_option autoImplicit false

namespace Audit.A3306s80

def claim_1 : Prop := ∀ (E : ℕ → ℚ) (T : ℕ → ℕ → ℚ) (Δ : ℕ → ℕ → ℚ) (n k : ℕ), E (2 * n + 2 * k) = ∑ j ∈ Finset.range (n + 1), ((-1 : ℚ) ^ ((j : ℤ) - (k : ℤ)) * (Nat.factorial (2 * j) : ℚ) * Δ j k / (2 : ℚ) ^ j) * T (2 * n) (2 * j)

end Audit.A3306s80
