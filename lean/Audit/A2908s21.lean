import Mathlib

set_option autoImplicit false

namespace Audit.A2908s21

def y2seq (n k : ℕ) : ℚ :=
  (((2 * k).factorial : ℕ) : ℚ)⁻¹ *
    ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℚ) * (2 : ℚ) ^ (k - j) *
        ∑ l ∈ Finset.range (j + 1),
          (j.choose l : ℚ) * (((2 * (l : ℤ) - (j : ℤ) : ℤ) : ℚ) ^ n)

def Tcent (n k : ℕ) : ℚ :=
  (((2 * k).factorial : ℕ) : ℚ)⁻¹ *
    ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℚ) * (-2 : ℚ) ^ (k - j) *
        ∑ l ∈ Finset.range (j + 1),
          (j.choose l : ℚ) * (((2 * (l : ℤ) - (j : ℤ) : ℤ) : ℚ) ^ (2 * n))

def claim_1 : Prop :=
  ∀ n k : ℕ,
    Tcent n k =
      ((2 : ℚ) ^ n)⁻¹ * (((2 * k).factorial : ℕ) : ℚ) *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℚ) * y2seq j k * Tcent (n - j) k

end Audit.A2908s21
