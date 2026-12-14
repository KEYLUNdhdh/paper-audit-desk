import Mathlib

set_option autoImplicit false

namespace Audit.A3306s63

def claim_1 : Prop := ∀ (r α n : ℕ) (W : ℕ → ℚ) (Wg : ℕ → ℕ → ℕ → ℚ), r = 3 → α = 1 → W n = Wg 1 n 1

end Audit.A3306s63
