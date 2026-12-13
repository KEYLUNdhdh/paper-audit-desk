import Mathlib

set_option autoImplicit false

namespace Audit.A3064s22

noncomputable def y1 (n k : ℕ) (z : ℂ) : ℂ :=
  (Nat.factorial k : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℂ) * (j : ℂ) ^ n * z ^ j
noncomputable def ExpR (n r : ℕ) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * ∑ k ∈ Finset.range (n + 1),
    (Nat.choose n k : ℂ) * (k : ℂ) ^ r
def claim_1 : Prop :=
  ∀ n r : ℕ, 2 ≤ n → 1 < r →
    y1 r n 1 = (2 : ℂ) ^ n / (Nat.factorial n : ℂ) * ExpR n r

end Audit.A3064s22
