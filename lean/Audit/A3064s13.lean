import Mathlib

set_option autoImplicit false

namespace Audit.A3064s13

def y2 (n k : ℕ) (lam : ℚ) : ℚ :=
  (((2 * k).factorial : ℚ))⁻¹ *
    ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℚ) * (2 : ℚ) ^ (k - j) *
        ∑ l ∈ Finset.range (j + 1),
          (Nat.choose j l : ℚ) *
            (((2 * (l : ℤ) - (j : ℤ) : ℚ)) ^ n) *
            lam ^ (2 * (l : ℤ) - (j : ℤ))
def claim_1 : Prop :=
  ∀ n k : ℕ,
    y2 n k 1 =
        (((2 * k).factorial : ℚ))⁻¹ *
          ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℚ) * (2 : ℚ) ^ (k - j) *
              ∑ l ∈ Finset.range (j + 1),
                (Nat.choose j l : ℚ) *
                  (((2 * (l : ℤ) - (j : ℤ) : ℚ)) ^ (2 * n)) ∧
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℚ) * (2 : ℚ) ^ (k - j) *
          ∑ l ∈ Finset.range (j + 1),
            (Nat.choose j l : ℚ) *
              (((2 * (l : ℤ) - (j : ℤ) : ℚ)) ^ (2 * n + 1)) = 0

end Audit.A3064s13
