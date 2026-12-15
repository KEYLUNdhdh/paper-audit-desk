import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s81

def claim_1 : Prop := ∀ (E : ℕ → ℚ) (T : ℕ → ℕ → ℚ) (n : ℕ), E (2 * n) = ∑ j ∈ Finset.range (n + 1), ((-1 : ℚ) ^ j * (Nat.factorial (2 * j) : ℚ) / (2 : ℚ) ^ j) * T (2 * n) (2 * j)

end Audit.A3306s81
