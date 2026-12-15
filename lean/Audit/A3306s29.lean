import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3306s29

noncomputable def claim_1 : Prop := ∀ (n : ℕ) (ω : ℂ), ω = Complex.exp (2 * Real.pi * Complex.I / 3) →
  (∑ k ∈ Finset.range (n + 1), (Nat.choose (3 * n) (3 * k) : ℂ) * (-1) ^ k)
    = (1 / 3) * ∑ j ∈ Finset.range 3, (1 - ω ^ j) ^ (3 * n)
  ∧ (1 / 3) * ∑ j ∈ Finset.range 3, (1 - ω ^ j) ^ (3 * n)
    = (3 : ℂ) ^ ((n : ℤ) - 1) * ((-Complex.sqrt (-3)) ^ n + (Complex.sqrt (-3)) ^ n)

end Audit.A3306s29
