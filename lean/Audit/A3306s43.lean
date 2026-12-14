import Mathlib

set_option autoImplicit false

namespace Audit.A3306s43

noncomputable def lehmerBase : PowerSeries ℝ :=
  PowerSeries.mk fun n => if n % 3 = 0 then 1 / (n.factorial : ℝ) else 0

noncomputable def W : ℕ → ℝ :=
  fun n => (n.factorial : ℝ) * lehmerBase⁻¹.coeff n

def claim_1 : Prop := ∀ n : ℕ, n ≥ 3 → ∃ k : ℤ, W (9 * n) - (if n % 2 = 0 then (1 : ℝ) else (-1 : ℝ)) = k * 27

end Audit.A3306s43
