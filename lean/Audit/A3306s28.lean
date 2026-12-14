import Mathlib

set_option autoImplicit false

namespace Audit.A3306s28

noncomputable def sq3 : ℂ := Complex.I * ↑(Real.sqrt 3)
noncomputable def omegaC : ℂ := (-1 + sq3) / 2
noncomputable def claim_1 : Prop :=
  ∀ n : ℕ,
    (∑ k ∈ Finset.range n, ((Nat.choose (3 * n) (3 * k + 1) : ℕ) : ℂ) * ((-1 : ℂ) ^ ((k : ℤ) - 1))
      = (1 / 3 : ℂ) * ∑ j ∈ Finset.range 3, omegaC ^ (2 * j) * (1 + omegaC ^ j) ^ (3 * n)) ∧
    (∑ k ∈ Finset.range n, ((Nat.choose (3 * n) (3 * k + 1) : ℕ) : ℂ) * ((-1 : ℂ) ^ ((k : ℤ) - 1))
      = (1 / 3 : ℂ) * (omegaC ^ 2 * (-3 * sq3) ^ n + omegaC * (3 * sq3) ^ n)) ∧
    (∑ k ∈ Finset.range (n + 1), ((Nat.choose (3 * n + 1) (3 * k) : ℕ) : ℂ) * ((-1 : ℂ) ^ k)
      = (1 / 3 : ℂ) * ∑ j ∈ Finset.range 3, (1 - omegaC ^ j) ^ (3 * n + 1)) ∧
    (∑ k ∈ Finset.range (n + 1), ((Nat.choose (3 * n + 1) (3 * k) : ℕ) : ℂ) * ((-1 : ℂ) ^ k)
      = (1 / 3 : ℂ) * ((-3 * sq3) ^ n * (1 - omegaC) + (3 * sq3) ^ n * (1 - omegaC ^ 2))) ∧
    (∑ k ∈ Finset.range (n + 1), ((Nat.choose (3 * n + 1) (3 * k + 1) : ℕ) : ℂ) * ((-1 : ℂ) ^ ((k : ℤ) - 1))
      = (1 / 3 : ℂ) * ∑ j ∈ Finset.range 3, omegaC ^ (2 * j) * (1 - omegaC ^ j) ^ (3 * n + 1)) ∧
    (∑ k ∈ Finset.range (n + 1), ((Nat.choose (3 * n + 1) (3 * k + 1) : ℕ) : ℂ) * ((-1 : ℂ) ^ ((k : ℤ) - 1))
      = (1 / 3 : ℂ) * (omegaC ^ 2 * (-3 * sq3) ^ n * (1 - omegaC) + omegaC * (3 * sq3) ^ n * (1 - omegaC ^ 2))) ∧
    (∑ k ∈ Finset.range n, ((Nat.choose (3 * n + 1) (3 * k + 2) : ℕ) : ℂ) * ((-1 : ℂ) ^ ((k : ℤ) - 1)) * 8
      = -(8 / 3 : ℂ) * ∑ j ∈ Finset.range 3, omegaC ^ j * (1 - omegaC ^ j) ^ (3 * n + 1)) ∧
    (∑ k ∈ Finset.range n, ((Nat.choose (3 * n + 1) (3 * k + 2) : ℕ) : ℂ) * ((-1 : ℂ) ^ ((k : ℤ) - 1)) * 8
      = -(8 / 3 : ℂ) * (omegaC * (-3 * sq3) ^ n * (1 - omegaC) + omegaC ^ 2 * (3 * sq3) ^ n * (1 - omegaC ^ 2))) ∧
    (∑ k ∈ Finset.range (n + 1), ((Nat.choose (3 * n + 2) (3 * k) : ℕ) : ℂ) * ((-1 : ℂ) ^ k)
      = (1 / 3 : ℂ) * ∑ j ∈ Finset.range 3, (1 - omegaC ^ j) ^ (3 * n + 2)) ∧
    (∑ k ∈ Finset.range (n + 1), ((Nat.choose (3 * n + 2) (3 * k) : ℕ) : ℂ) * ((-1 : ℂ) ^ k)
      = (1 / 3 : ℂ) * ((-3 * sq3) ^ n * (1 - omegaC) ^ 2 + (3 * sq3) ^ n * (1 - omegaC ^ 2) ^ 2)) ∧
    (∑ k ∈ Finset.range (n + 1), ((Nat.choose (3 * n + 2) (3 * k + 1) : ℕ) : ℂ) * ((-1 : ℂ) ^ ((k : ℤ) - 1))
      = (1 / 3 : ℂ) * ∑ j ∈ Finset.range 3, omegaC ^ (2 * j) * (1 - omegaC ^ j) ^ (3 * n + 2)) ∧
    (∑ k ∈ Finset.range (n + 1), ((Nat.choose (3 * n + 2) (3 * k + 1) : ℕ) : ℂ) * ((-1 : ℂ) ^ ((k : ℤ) - 1))
      = (1 / 3 : ℂ) * (omegaC ^ 2 * (-3 * sq3) ^ n * (1 - omegaC) ^ 2 + omegaC * (3 * sq3) ^ n * (1 - omegaC ^ 2) ^ 2)) ∧
    (∑ k ∈ Finset.range (n + 1), ((Nat.choose (3 * n + 2) (3 * k + 2) : ℕ) : ℂ) * ((-1 : ℂ) ^ ((k : ℤ) - 1)) * 8
      = -(8 / 3 : ℂ) * ∑ j ∈ Finset.range 3, omegaC ^ j * (1 - omegaC ^ j) ^ (3 * n + 2)) ∧
    (∑ k ∈ Finset.range (n + 1), ((Nat.choose (3 * n + 2) (3 * k + 2) : ℕ) : ℂ) * ((-1 : ℂ) ^ ((k : ℤ) - 1)) * 8
      = -(8 / 3 : ℂ) * (omegaC ^ 2 * (-3 * sq3) ^ n * (1 - omegaC) ^ 2 + omegaC * (3 * sq3) ^ n * (1 - omegaC ^ 2) ^ 2))

end Audit.A3306s28
