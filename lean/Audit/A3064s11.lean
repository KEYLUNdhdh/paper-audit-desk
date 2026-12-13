import Mathlib

set_option autoImplicit false

namespace Audit.A3064s11

noncomputable def y1 (n k : ℕ) (lam : ℂ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (j : ℂ) ^ n * lam ^ j
noncomputable def y2 (n k : ℕ) (lam : ℂ) : ℂ :=
  ((2 * k).factorial : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (2 : ℂ) ^ (k - j) *
    ∑ l ∈ Finset.range (j + 1), (j.choose l : ℂ) * (((2 * (l : ℤ) - (j : ℤ) : ℂ)) ^ n) * lam ^ (2 * (l : ℤ) - (j : ℤ))
noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ),
    y1 n (2 * k) lam = lam ^ k * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (k : ℂ) ^ (n - j) * y2 j k lam

end Audit.A3064s11
