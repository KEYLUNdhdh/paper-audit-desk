import Mathlib

set_option autoImplicit false

namespace Audit.A2892s13

noncomputable def eFun (x : ℚ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
noncomputable def Sval (ω : ℤ → ℤ → ℂ) (k n c h : ℤ) : ℂ :=
  ∑ d ∈ Finset.filter (fun d => Int.gcd d (n * c) = 1) (Finset.Icc 1 (n * c)),
    (ω d (n * c)) ^ (-3 : ℤ) * eFun ((-(c : ℚ) * d) / h) * eFun (((k : ℚ) * d) / (n * c))
noncomputable def rootSum (n c k h : ℤ) : ℂ :=
  ∑ m ∈ Finset.filter (fun m => Int.ModEq (8 * n * c) (m ^ 2) (1 - 8 * k + 8 * c ^ 2 * (n / h))) (Finset.Icc 0 (4 * n * c - 1)),
    eFun ((m : ℚ) / (4 * n * c))
def claim_1 : Prop :=
  ∀ (ω : ℤ → ℤ → ℂ) (n h c k : ℤ), 0 < n → 0 < c → 0 < h → h ∣ n →
    Sval ω k n c h = (-Complex.I * (Real.sqrt ((n * c : ℤ) : ℝ) : ℂ) / 2) * rootSum n c k h

end Audit.A2892s13
