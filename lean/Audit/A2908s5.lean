import Mathlib

set_option autoImplicit false

namespace Audit.A2908s5

def Bval (n k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℚ) * (j : ℚ) ^ n
def claim_1 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ m : ℕ → ℚ, m 0 ≠ 0 → ∀ k : ℕ,
    (∑ v ∈ Finset.range d, m v * Bval (d - v) k) =
      (2 : ℚ) ^ ((k : ℤ) - (d : ℤ)) * (Nat.choose k d : ℚ)

end Audit.A2908s5
