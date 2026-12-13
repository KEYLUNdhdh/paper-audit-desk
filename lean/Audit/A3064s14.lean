import Mathlib

set_option autoImplicit false

namespace Audit.A3064s14

noncomputable def y1 (n k : ℕ) (lam : ℂ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (j : ℂ) ^ n * lam ^ j
noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ),
    (∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * ((- (k : ℂ)) ^ (n - j)) * y1 j (2 * k) 1) =
      ((k.factorial : ℂ) / ((2 * k).factorial : ℂ)) *
        ∑ j ∈ Finset.range (n + 1), ((-1 : ℂ) ^ (n - j)) * (n.choose j : ℂ) *
          ∑ v ∈ Finset.range (k + 1), y1 j v 1 * y1 (n - j) (k - v) 1

end Audit.A3064s14
