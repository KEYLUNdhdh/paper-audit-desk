import Mathlib

set_option autoImplicit false

namespace Audit.A3306s15

noncomputable def claim_1 : Prop := ∀ (W : ℕ → ℤ) (m : ℕ), Int.ModEq 27 (W (18 * m)) 1 ∧ Int.ModEq 27 (W (18 * m + 3)) (-1) ∧ Int.ModEq 27 (W (18 * m + 6)) (-8) ∧ Int.ModEq 27 (W (18 * m + 9)) (-1) ∧ Int.ModEq 27 (W (18 * m + 12)) 1 ∧ Int.ModEq 27 (W (18 * m + 15)) 8

end Audit.A3306s15
