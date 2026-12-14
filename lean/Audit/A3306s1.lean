import Mathlib

set_option autoImplicit false

namespace Audit.A3306s1

noncomputable def claim_1 : Prop := ∀ (W : ℕ → ℤ) (n : ℕ), W 0 = 1 ∧ (1 ≤ n → W (3 * n) = -∑ k ∈ Finset.range n, (Nat.choose (3 * n) (3 * k) : ℤ) * W (3 * k))

end Audit.A3306s1
