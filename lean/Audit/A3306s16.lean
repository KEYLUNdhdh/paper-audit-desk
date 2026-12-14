import Mathlib

set_option autoImplicit false

namespace Audit.A3306s16

noncomputable def claim_1 : Prop := ∀ (W : ℕ → ℤ) (n : ℕ), Int.ModEq 81 (W (27 * n)) ((-1 : ℤ) ^ n) ∧ Int.ModEq 81 (W (27 * n + 3)) ((-1 : ℤ) ^ (n - 1)) ∧ Int.ModEq 81 (W (27 * n + 6)) (((-1 : ℤ) ^ n) * 19) ∧ Int.ModEq 81 (W (27 * n + 24)) (((-1 : ℤ) ^ n) * 19) ∧ Int.ModEq 81 (W (27 * n + 15)) (((-1 : ℤ) ^ (n - 1)) * 19) ∧ Int.ModEq 81 (W (27 * n + 9)) (((-1 : ℤ) ^ n) * 26) ∧ Int.ModEq 81 (W (27 * n + 21)) (((-1 : ℤ) ^ n) * 26) ∧ Int.ModEq 81 (W (27 * n + 12)) (((-1 : ℤ) ^ n) * 28) ∧ Int.ModEq 81 (W (27 * n + 18)) (((-1 : ℤ) ^ n) * 28)

end Audit.A3306s16
