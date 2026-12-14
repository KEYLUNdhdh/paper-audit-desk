import Mathlib

set_option autoImplicit false

namespace Audit.A3306s36

noncomputable def claim_1 : Prop := ∀ (n : ℕ), (Odd n → (∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * n + 1) (3 * k + 1) : ℚ) * ((-1 : ℚ) ^ ((k : ℤ) - 1))) = ((-1 : ℚ) ^ ((((n : ℤ) - 1) / 2))) * ((3 : ℚ) ^ (((3 * (n : ℤ) - 1) / 2)))) ∧ (Even n → (∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * n + 1) (3 * k + 1) : ℚ) * ((-1 : ℚ) ^ ((k : ℤ) - 1))) = ((-1 : ℚ) ^ ((((n : ℤ) / 2) + 1))) * ((3 : ℚ) ^ (((3 * (n : ℤ)) / 2))))

end Audit.A3306s36
