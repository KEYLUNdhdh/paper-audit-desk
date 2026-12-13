import Mathlib

set_option autoImplicit false

namespace Audit.A3064s6

noncomputable def y1 (n k : ℕ) (z : ℂ) : ℂ :=
  (Nat.factorial k : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℂ) * (j : ℂ) ^ n * z ^ j
def claim_1 : Prop :=
  ∀ n k : ℕ, ∀ z : ℂ, z ≠ 0 → 1 ≤ k →
    y1 (n + 1) k z = (k : ℂ) * y1 n k z - y1 n (k - 1) z

end Audit.A3064s6
