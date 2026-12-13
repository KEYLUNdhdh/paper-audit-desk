import Mathlib

set_option autoImplicit false

namespace Audit.A3064s24

noncomputable def y1 (n k : ℕ) (z : ℂ) : ℂ :=
  (Nat.factorial k : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℂ) * (j : ℂ) ^ n * z ^ j
noncomputable def EulerNeg (n k : ℕ) (z : ℂ) : ℂ :=
  ((2 : ℂ) ^ k)⁻¹ * ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℂ) * (j : ℂ) ^ n * z ^ j
def claim_1 : Prop :=
  ∀ n k : ℕ, ∀ z : ℂ,
    EulerNeg n k z = (Nat.factorial k : ℂ) * ((2 : ℂ) ^ k)⁻¹ * y1 n k z

end Audit.A3064s24
