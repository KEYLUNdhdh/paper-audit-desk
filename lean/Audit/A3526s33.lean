import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s33

noncomputable def phiFun (k i : ℕ) (c : ℝ) : ℝ :=
  (Nat.choose k (i + 1) : ℝ) * (i : ℝ) ^ (i + 1) * (c * ((k : ℝ) - 1) - (i : ℝ) - 1) ^ (k - i - 1) / (c * ((k : ℝ) - 1)) ^ k

def claim_1 : Prop :=
  ∀ k i : ℕ, ∀ c : ℝ, 1 < c → 2 ≤ i →
    phiFun k i c ≤ (i : ℝ) ^ (i + 1) * Real.exp (-(((i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) - 1) / (c * ((k : ℝ) - 1)))) / ((Nat.factorial (i + 1) : ℝ) * c ^ (i + 1)) ∧
    (i : ℝ) ^ (i + 1) * Real.exp (-(((i : ℝ) + 1) * ((k : ℝ) - (i : ℝ) - 1) / (c * ((k : ℝ) - 1)))) / ((Nat.factorial (i + 1) : ℝ) * c ^ (i + 1)) ≤ (Real.exp (1 - ((k : ℝ) - (i : ℝ)) / ((k : ℝ) * c)) / c) ^ (i + 1)

end Audit.A3526s33
