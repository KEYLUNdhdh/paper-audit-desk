import Mathlib

set_option autoImplicit false

namespace Audit.A3064s2

noncomputable def y1 (n k : ℕ) (z : ℂ) : ℂ :=
  (Nat.factorial k : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℂ) * (j : ℂ) ^ n * z ^ j
def claim_1 : Prop :=
  ∀ n k : ℕ, ∀ z : ℂ, z ≠ 0 →
    (k : ℂ) ^ n * z ^ k =
      ∑ l ∈ Finset.range (k + 1),
        (-1) ^ (k - l) * (Nat.choose k l : ℂ) * (Nat.factorial l : ℂ) * y1 n l z

end Audit.A3064s2
