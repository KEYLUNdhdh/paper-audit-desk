import Mathlib

set_option autoImplicit false

namespace Audit.A2892s67

noncomputable def paperExponential (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

noncomputable def paperOmegaMultiplier (d c : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (-(d : ℝ) / (c : ℝ)))

noncomputable def paperGeneralizedKloosterman (k n c h : ℕ) : ℂ :=
  (Finset.Icc 1 (n * c)).filter (fun d => Nat.gcd d (n * c) = 1) |>.sum fun d =>
    paperOmegaMultiplier d (n * c) ^ (-3 : ℤ) *
      paperExponential (-(c : ℝ) * (d : ℝ) / (h : ℝ)) *
      paperExponential ((k : ℝ) * (d : ℝ) / ((n : ℝ) * (c : ℝ)))

def claim_1 : Prop :=
  ∀ n h k c : ℕ,
    0 < n → 0 < h → 0 < k → 0 < c → h ∣ n →
      ‖paperGeneralizedKloosterman k n c h‖ ≤ 1

end Audit.A2892s67
