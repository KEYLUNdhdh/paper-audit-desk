import Mathlib

set_option autoImplicit false

namespace Audit.A3064s1

noncomputable def y1 (n k : ℕ) (lam : ℂ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (j : ℂ) ^ n * lam ^ j
noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ) (lam : ℂ), 1 ≤ n →
    y1 n k lam = (k.factorial : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (j : ℂ) ^ n * lam ^ j

end Audit.A3064s1
