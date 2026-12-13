import Mathlib

set_option autoImplicit false

namespace Audit.A3064s12

noncomputable def y2 (n k : ℕ) (lam : ℂ) : ℂ :=
  ((2 * k).factorial : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (2 : ℂ) ^ (k - j) *
    ∑ l ∈ Finset.range (j + 1), (j.choose l : ℂ) * (((2 * (l : ℤ) - (j : ℤ) : ℂ)) ^ n) * lam ^ (2 * (l : ℤ) - (j : ℤ))
noncomputable def y2one (n k : ℕ) : ℂ :=
  y2 n k 1
noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ),
    y2one n k = ((2 * k).factorial : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (2 : ℂ) ^ (k - j) *
      ∑ l ∈ Finset.range (j + 1), (j.choose l : ℂ) * (((2 * (l : ℤ) - (j : ℤ) : ℂ)) ^ n)

end Audit.A3064s12
