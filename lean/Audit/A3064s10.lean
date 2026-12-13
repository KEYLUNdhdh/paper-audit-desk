import Mathlib

set_option autoImplicit false

namespace Audit.A3064s10

noncomputable def y1 (n k : ℕ) (lam : ℂ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (j : ℂ) ^ n * lam ^ j
noncomputable def y2 (n k : ℕ) (lam : ℂ) : ℂ :=
  ((2 * k).factorial : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (2 : ℂ) ^ (k - j) *
    ∑ l ∈ Finset.range (j + 1), (j.choose l : ℂ) * (((2 * (l : ℤ) - (j : ℤ) : ℂ)) ^ n) * lam ^ (2 * (l : ℤ) - (j : ℤ))
noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ),
    y2 n k lam = ((k.factorial : ℂ) / ((2 * k).factorial : ℂ)) *
      ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (n - l)) * (n.choose l : ℂ) * y1 l j lam * y1 (n - l) (k - j) (lam⁻¹)

end Audit.A3064s10
