import Mathlib

set_option autoImplicit false

namespace Audit.A3306s27

noncomputable def omegaC : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
noncomputable def claim_1 : Prop := ∀ (n : ℕ), (∑ k ∈ Finset.range n, (Nat.choose (3 * n) (3 * k + 1) : ℚ) * ((-1 : ℚ) ^ ((k : ℤ) - 1))) = (1 / 3 : ℚ) * (∑ j ∈ Finset.range 3, (1 : ℚ) ^ (2 * j) * (1 + (1 : ℚ) ^ j) ^ (3 * n))

end Audit.A3306s27
