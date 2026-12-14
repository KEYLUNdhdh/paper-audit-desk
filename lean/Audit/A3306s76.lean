import Mathlib

set_option autoImplicit false

namespace Audit.A3306s76

noncomputable def pf : ℕ → ℂ → ℂ := fun n x => x * ∏ j ∈ Finset.Ico 1 n, (x + (n : ℂ) / 2 - (j : ℂ))
noncomputable def claim_1 : Prop := ∃ t : ℕ → ℕ → ℂ, ∀ n : ℕ, ∀ x : ℂ, pf n x = ∑' k : ℕ, t n k * x ^ k

end Audit.A3306s76
