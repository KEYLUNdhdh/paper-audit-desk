import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s18

noncomputable def yOne (n k : ℕ) : ℝ :=
  (1 / (Nat.factorial k : ℝ)) *
    ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * (j : ℝ) ^ n * (1 : ℝ) ^ j

noncomputable def Lnum (a b : ℝ) (n k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1),
    (Nat.choose k m : ℝ) *
      ((m : ℝ) * a + ((k - m : ℕ) : ℝ) * b) ^ n

noncomputable def fnum (a b : ℝ) (j : ℤ) : ℝ :=
  (a ^ j - b ^ j) / (a - b)

def claim_1 : Prop :=
  ∀ (a b c : ℝ) (n k : ℕ),
    a + b = 1 →
    a * b = -1 →
    (a - b) / 2 = c →
    c = Real.sqrt 5 / 2 →
    Lnum a b n k =
      (Nat.factorial k : ℝ) *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℝ) *
            (2 * c) ^ (n - j) *
            yOne (n - j) k *
            (fnum a b (j : ℤ) * (a - 2 * c * (k : ℝ) ^ j) +
              fnum a b ((j : ℤ) - 1))

end Audit.A3064s18
