import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3496s32

noncomputable def cval2 : ℝ := 1.666
noncomputable def phi2 (k i : ℕ) : ℝ :=
  (Nat.choose k (i + 1) : ℝ) * (i : ℝ) ^ (i + 1) *
    (cval2 * ((k : ℝ) - 1) - (i : ℝ) - 1) ^ (k - i - 1) /
    (cval2 * ((k : ℝ) - 1)) ^ k
noncomputable def rho2 (j : ℕ) : ℝ :=
  if j = 1 then 0 else if j = 2 then 0 else if j = 3 then 1 / 8 else 1
noncomputable def sumNum2 (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (k - 1), rho2 i * phi2 k i
noncomputable def sumDen2 (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (k - 1), (((i : ℝ) + 1) / (i : ℝ)) * rho2 i * phi2 k i
noncomputable def ratio2 (k : ℕ) : ℝ := sumNum2 k / sumDen2 k
noncomputable def largestOne2 (k : ℕ) (s : ℝ) : ℝ :=
  s * (cval2 - 1) / (cval2 *
    (1 - Real.exp (-(((k : ℝ) - 1) / (cval2 * ((k : ℝ) - 1) - 1)))))
noncomputable def largestTwo2 (k : ℕ) (s : ℝ) : ℝ := s * ratio2 k
def claim_1 : Prop :=
  ∀ k : ℕ, 10 < k → k ≤ 20000 →
    (∀ s : ℝ, 0 < s →
      largestTwo2 k s + 0.028 * s ≤ largestOne2 k s) ∧
    (cval2 - 1) / cval2 ^ 2 - 1 / 1000000 - sumNum2 k ≥ 0.004

end Audit.A3496s32
