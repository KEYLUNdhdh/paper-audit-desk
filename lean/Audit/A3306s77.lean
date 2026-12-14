import Mathlib

set_option autoImplicit false

namespace Audit.A3306s77

noncomputable def pf : ℕ → ℂ → ℂ := fun n x => x * ∏ j ∈ Finset.Ico 1 n, (x + (n : ℂ) / 2 - (j : ℂ))
noncomputable def claim_1 : Prop := ∃ T : ℕ → ℕ → ℂ, ∀ n : ℕ, ∀ x : ℂ, x ^ n = ∑' k : ℕ, T n k * pf k x

end Audit.A3306s77
