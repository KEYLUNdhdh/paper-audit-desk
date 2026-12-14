import Mathlib

set_option autoImplicit false

namespace Audit.A3306s68

noncomputable def claim_1 : Prop := ∀ (W : ℕ → ℂ) (ω : ℂ) (α n : ℕ), 0 < α → ω = (-1 + Complex.sqrt (-3)) / 2 → W n = ∑ k ∈ Finset.range (n + 1), (-1 / 3 : ℂ) ^ k * (Nat.choose (α + n) (n - k) : ℂ) * (Nat.choose (α + k - 1) k : ℂ) * (∑ i1 ∈ Finset.range (k + 1), ∑ i2 ∈ Finset.range (k + 1 - i1), (Nat.factorial k : ℂ) / ((Nat.factorial i1 : ℂ) * (Nat.factorial i2 : ℂ) * (Nat.factorial (k - i1 - i2) : ℂ)) * ((i1 : ℂ) + (i2 : ℂ) * ω + ((k - i1 - i2 : ℕ) : ℂ) * ω ^ 2) ^ n)

end Audit.A3306s68
