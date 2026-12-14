import Mathlib

set_option autoImplicit false

namespace Audit.A3306s29

noncomputable def sq3 : ℂ := Complex.I * ↑(Real.sqrt 3)
noncomputable def omegaC : ℂ := (-1 + sq3) / 2
noncomputable def claim_1 : Prop :=
  ∀ n : ℕ,
    (∑ k ∈ Finset.range (n + 1), ((Nat.choose (3 * n) (3 * k) : ℕ) : ℂ) * ((-1 : ℂ) ^ k)
      = (1 / 3 : ℂ) * ∑ j ∈ Finset.range 3, (1 - omegaC ^ j) ^ (3 * n)) ∧
    (∑ k ∈ Finset.range (n + 1), ((Nat.choose (3 * n) (3 * k) : ℕ) : ℂ) * ((-1 : ℂ) ^ k)
      = (3 : ℂ) ^ (n - 1) * (((-sq3) ^ n) + (sq3 ^ n)))

end Audit.A3306s29
