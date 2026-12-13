import Mathlib

set_option autoImplicit false

namespace Audit.A3064s16

def yOne (n k : ℕ) : ℚ :=
  ((Nat.factorial k : ℚ)⁻¹) * ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℚ) * (j : ℚ) ^ n

def yTwo (n k : ℕ) : ℚ :=
  ((Nat.factorial (2 * k) : ℚ)⁻¹) * ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℚ) * (2 : ℚ) ^ (k - j) * ∑ l ∈ Finset.range (j + 1),
      (Nat.choose j l : ℚ) * ((2 : ℚ) * (l : ℚ) - (j : ℚ)) ^ n

def claim_1 : Prop :=
  ∀ n k : ℕ, yOne n (2 * k) =
    ∑ j ∈ Finset.range (n / 2 + 1),
      (Nat.choose n (2 * j) : ℚ) * (k : ℚ) ^ (n - 2 * j) * yTwo j k

end Audit.A3064s16
