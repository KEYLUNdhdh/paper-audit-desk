import Mathlib

set_option autoImplicit false

namespace Audit.A3064s23

def expPow (n r : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (k : ℝ) ^ r * x ^ k * (1 - x) ^ (n - k)
def bernoulliPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * ((bernoulli j : ℚ) : ℝ) * x ^ (m - j)
def claim_1 : Prop :=
  ∀ (n r : ℕ), 2 ≤ n → 1 ≤ r → 1 < r →
    ∫ x in (0 : ℝ)..1, expPow n r x =
      (bernoulliPoly (r + 1) ((n : ℝ) + 1) - bernoulliPoly (r + 1) 0) / (((n : ℝ) + 1) * ((r : ℝ) + 1))

end Audit.A3064s23
