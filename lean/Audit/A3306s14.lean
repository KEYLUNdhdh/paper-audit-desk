import Mathlib

set_option autoImplicit false

namespace Audit.A3306s14

noncomputable def claim_1 : Prop := ∀ (W : ℕ → ℤ), W 0 = 1 ∧ W 3 = -1 ∧ W 6 = 19 ∧ Int.ModEq 27 (W 6) (-8) ∧ (∀ n : ℕ, 3 ≤ n → W (9 * n) = -∑ k ∈ Finset.range (3 * n), (Nat.choose (9 * n) (3 * k) : ℤ) * W (3 * k) ∧ Int.ModEq 27 (W (9 * n)) ((-1 : ℤ) ^ n)) ∧ W 9 = -1513 ∧ Int.ModEq 27 (W 9) (-1) ∧ W 18 = 105261234643 ∧ Int.ModEq 27 (W 18) 1 ∧ (∀ n : ℕ, 2 ≤ n → W (9 * n + 3) = -∑ k ∈ Finset.range (3 * n + 2), (Nat.choose (9 * n + 3) (3 * k) : ℤ) * W (3 * k) ∧ Int.ModEq 27 (W (9 * n + 3)) ((-1 : ℤ) ^ (n - 1))) ∧ W 12 = 315523 ∧ Int.ModEq 27 (W 12) 1 ∧ (∀ n : ℕ, 2 ≤ n → W (9 * n + 6) = -∑ k ∈ Finset.range (3 * n + 2), (Nat.choose (9 * n + 6) (3 * k) : ℤ) * W (3 * k) ∧ Int.ModEq 27 (W (9 * n + 6)) ((-1 : ℤ) ^ (n - 1) * 8)) ∧ W 15 = -136085041 ∧ Int.ModEq 27 (W 15) 8

end Audit.A3306s14
