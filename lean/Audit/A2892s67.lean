import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s67

noncomputable def eFun : ℂ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * x)
noncomputable def kloostermanS : (ℤ → ℤ → ℂ) → ℤ → ℤ → ℤ → ℤ → ℂ :=
  fun ω k n h c => ∑ d ∈ Finset.filter (fun d => Int.gcd d (n * c) = 1) (Finset.Icc 1 (n * c)),
    ((ω d (n * c)) ^ 3)⁻¹ * eFun (-(c : ℂ) * (d : ℂ) / (h : ℂ)) * eFun ((k : ℂ) * (d : ℂ) / ((n : ℂ) * (c : ℂ)))
def claim_1 : Prop :=
  ∀ n h k : ℤ, 0 < n → 0 < h → 0 < k →
    ∀ ω : ℤ → ℤ → ℂ, ∀ c : ℤ, 0 < c →
      ‖kloostermanS ω k n h c‖ ≤ 1

end Audit.A2892s67
