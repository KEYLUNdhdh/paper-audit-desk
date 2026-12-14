import Mathlib

set_option autoImplicit false

namespace Audit.A3306s87

noncomputable def ωc : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
noncomputable def s3 : ℂ := (Real.sqrt 3 : ℂ) * Complex.I
def claim_1 : Prop := ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * n + 1) (3 * k + 1) : ℂ) * (-1 : ℂ) ^ ((k : ℤ) - 1) = 1 / 3 * ∑ j ∈ Finset.range 3, ωc ^ (2 * j) * (1 - ωc ^ j) ^ (3 * n + 1) ∧ 1 / 3 * ∑ j ∈ Finset.range 3, ωc ^ (2 * j) * (1 - ωc ^ j) ^ (3 * n + 1) = 1 / 3 * ((ωc ^ 2 - 1) * (-3 * s3) ^ n + (ωc - 1) * (3 * s3) ^ n) ∧ ∑ k ∈ Finset.range n, (Nat.choose (3 * n + 1) (3 * k + 2) : ℂ) * (-1 : ℂ) ^ ((k : ℤ) - 1) * 8 = -8 / 3 * ∑ j ∈ Finset.range 3, ωc ^ j * (1 - ωc ^ j) ^ (3 * n + 1) ∧ -8 / 3 * ∑ j ∈ Finset.range 3, ωc ^ j * (1 - ωc ^ j) ^ (3 * n + 1) = -8 / 3 * ((ωc - ωc ^ 2) * (-3 * s3) ^ n + (ωc ^ 2 - ωc) * (3 * s3) ^ n) ∧ ∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * n + 2) (3 * k) : ℂ) * (-1 : ℂ) ^ k = 1 / 3 * ∑ j ∈ Finset.range 3, (1 - ωc ^ j) ^ (3 * n + 2) ∧ 1 / 3 * ∑ j ∈ Finset.range 3, (1 - ωc ^ j) ^ (3 * n + 2) = -(ωc * (-3 * s3) ^ n + ωc ^ 2 * (3 * s3) ^ n) ∧ ∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * n + 2) (3 * k + 1) : ℂ) * (-1 : ℂ) ^ ((k : ℤ) - 1) = 1 / 3 * ∑ j ∈ Finset.range 3, ωc ^ (2 * j) * (1 - ωc ^ j) ^ (3 * n + 2) ∧ 1 / 3 * ∑ j ∈ Finset.range 3, ωc ^ (2 * j) * (1 - ωc ^ j) ^ (3 * n + 2) = -((-3 * s3) ^ n + (3 * s3) ^ n) ∧ ∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * n + 2) (3 * k + 2) : ℂ) * (-1 : ℂ) ^ ((k : ℤ) - 1) * 8 = -8 / 3 * ∑ j ∈ Finset.range 3, ωc ^ j * (1 - ωc ^ j) ^ (3 * n + 2) ∧ -8 / 3 * ∑ j ∈ Finset.range 3, ωc ^ j * (1 - ωc ^ j) ^ (3 * n + 2) = 8 * (ωc ^ 2 * (-3 * s3) ^ n + ωc * (3 * s3) ^ n))

end Audit.A3306s87
