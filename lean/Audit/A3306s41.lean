import Mathlib

set_option autoImplicit false

namespace Audit.A3306s41

noncomputable def claim_1 : Prop := ∀ (n : ℕ), (Odd n → (∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * n + 2) (3 * k + 2) : ℚ) * ((-1 : ℚ) ^ ((k : ℤ) - 1)) * 8) = ((-1 : ℚ) ^ ((((n : ℤ) + 1) / 2))) * 8 * ((3 : ℚ) ^ (((3 * (n : ℤ) + 1) / 2)))) ∧ (Even n → (∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * n + 2) (3 * k + 2) : ℚ) * ((-1 : ℚ) ^ ((k : ℤ) - 1)) * 8) = ((-1 : ℚ) ^ (((n : ℤ) / 2))) * 8 * ((3 : ℚ) ^ (((3 * (n : ℤ)) / 2))))

end Audit.A3306s41
