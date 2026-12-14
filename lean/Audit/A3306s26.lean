import Mathlib

set_option autoImplicit false

namespace Audit.A3306s26

noncomputable def omegaC : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
noncomputable def claim_1 : Prop := ∀ (n : ℕ) (x : ℂ), (∑ k ∈ Finset.range n, (Nat.choose (3 * n) (3 * k + 2) : ℂ) * x ^ (3 * k + 2)) = (1 / 3 : ℂ) * (∑ j ∈ Finset.range 3, omegaC ^ j * (1 + omegaC ^ j) ^ (3 * n))

end Audit.A3306s26
