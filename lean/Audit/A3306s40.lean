import Mathlib

set_option autoImplicit false

namespace Audit.A3306s40

noncomputable def omegaC : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
noncomputable def sqrtNegThree : ℂ := Complex.I * (Real.sqrt 3 : ℂ)
noncomputable def claim_1 : Prop := ∀ (n : ℕ), ((∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * n + 2) (3 * k + 2) : ℂ) * ((-1 : ℂ) ^ ((k : ℤ) - 1)) * 8) = (-8 / 3 : ℂ) * (∑ j ∈ Finset.range 3, omegaC ^ j * (1 - omegaC ^ j) ^ (3 * n + 2))) ∧ ((-8 / 3 : ℂ) * (∑ j ∈ Finset.range 3, omegaC ^ j * (1 - omegaC ^ j) ^ (3 * n + 2)) = (-8 / 3 : ℂ) * (omegaC ^ 2 * (-3 * sqrtNegThree) ^ n * (1 - omegaC) ^ 2 + omegaC * (3 * sqrtNegThree) ^ n * (1 - omegaC ^ 2) ^ 2)) ∧ ((-8 / 3 : ℂ) * (omegaC ^ 2 * (-3 * sqrtNegThree) ^ n * (1 - omegaC) ^ 2 + omegaC * (3 * sqrtNegThree) ^ n * (1 - omegaC ^ 2) ^ 2) = 8 * (omegaC ^ 2 * (-3 * sqrtNegThree) ^ n + omegaC * (3 * sqrtNegThree) ^ n))

end Audit.A3306s40
