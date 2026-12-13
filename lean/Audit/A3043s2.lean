import Mathlib

set_option autoImplicit false

namespace Audit.A3043s2

noncomputable def fFun (b h x : ℝ) : ℝ :=
  Real.exp (2 * Real.pi * h * x) / (2 * Real.cosh (Real.pi * b * x))

noncomputable def Jf (b h : ℝ) (L : ℕ) (x : Fin L → ℝ) : ℝ :=
  ∫ t : ℝ, ∏ j : Fin L, fFun b h (x j + t)

def claim_1 : Prop :=
  ∀ (b h : ℝ) (L : ℕ) (x : Fin L → ℝ),
    0 < b →
    0 < L →
    (∀ j k : Fin L, j ≠ k → x j ≠ x k) →
    Real.sin (Real.pi * (L : ℝ) * (1 / 2 - h / b)) ≠ 0 →
    Jf b h L x =
      1 / (2 ^ L * b * Real.sin (Real.pi * (L : ℝ) * (1 / 2 - h / b))) *
        ∑ j : Fin L,
          ∏ k ∈ Finset.univ.filter (fun k : Fin L => k ≠ j),
            Real.exp (2 * Real.pi * h * (x k - x j)) /
              Real.sinh (Real.pi * b * (x k - x j))

end Audit.A3043s2
