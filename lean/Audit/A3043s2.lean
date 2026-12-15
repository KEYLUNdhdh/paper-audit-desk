import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3043s2

noncomputable def testFactor (L : ℕ) (b h : ℝ) (x : Fin L → ℝ) (j k : Fin L) : ℝ :=
  if j = k then
    0
  else
    Real.exp (2 * Real.pi * h * (x k - x j)) /
      Real.sinh (Real.pi * b * (x k - x j))

noncomputable def testProduct (L : ℕ) (b h : ℝ) (x : Fin L → ℝ) (j : Fin L) : ℝ :=
  ∏ k : Fin L, testFactor L b h x j k

noncomputable def testJ (L : ℕ) (f : ℝ → ℝ) (x : Fin L → ℝ) : ℝ :=
  ∫ t : ℝ, ∏ k : Fin L, f (x k + t)

noncomputable def claim_1 : Prop :=
  ∀ (L : ℕ) (b h : ℝ) (x : Fin L → ℝ),
    0 < L → b > 0 →
    testJ L (fun z => Real.exp (2 * Real.pi * h * z) /
      (2 * Real.cosh (Real.pi * b * z))) x =
      (1 / ((2 : ℝ) ^ L * b *
        Real.sin (Real.pi * L * (1 / 2 - h / b)))) *
        ∑ j : Fin L, testProduct L b h x j

end Audit.A3043s2
