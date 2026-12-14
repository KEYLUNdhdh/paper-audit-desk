import Mathlib

set_option autoImplicit false

namespace Audit.A3323s4

noncomputable def inner_term (i : ℕ) : ℝ :=
  (Nat.factorial (2 * i - 2) : ℝ) /
    ((Nat.factorial (i - 1) : ℝ) * (Nat.factorial i : ℝ) * (2 : ℝ) ^ (2 * i - 1)) *
    ((3 : ℝ) / 4) ^ i

noncomputable def C_coeff (m : ℕ) : ℝ :=
  if m = 0 then 0
  else if m = 1 then 0
  else 1 / ((2 * m + 1 : ℕ) : ℝ) -
    (4 : ℝ) ^ (m - 1) / (3 : ℝ) ^ m *
      (1 - 8 * (Finset.Icc 2 m).sum inner_term)

noncomputable def f_func (x : ℝ) : ℝ :=
  Real.arctan x - 3 * x / (2 + Real.sqrt (1 + x ^ 2))

def claim_1 : Prop :=
  ∀ (k : ℕ) (x : ℝ), 1 ≤ k → 0 < x → x ≤ Real.sqrt 3 / 2 →
    (Finset.range (2 * k + 2)).sum
        (fun m => (-1 : ℝ) ^ m * C_coeff m * x ^ (2 * m + 1))
      < f_func x ∧
      f_func x <
        (Finset.range (2 * k + 1)).sum
          (fun m => (-1 : ℝ) ^ m * C_coeff m * x ^ (2 * m + 1))

end Audit.A3323s4
