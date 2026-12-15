import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3268s33

noncomputable def degGamma (lam : ℝ) (s : ℂ) : ℂ :=
  (lam : ℂ) ^ (-s) * Complex.Gamma s * Complex.Gamma ((lam : ℂ)⁻¹ - s) / Complex.Gamma ((lam : ℂ)⁻¹)

def claim_1 : Prop :=
  ∀ lam : ℝ, ∀ s : ℂ,
    0 < lam → lam < 1 → 0 < s.re → s.re < lam⁻¹ →
    (lam : ℂ) ^ (-s) * degGamma lam s =
      (lam : ℂ) ^ (-((lam : ℂ)⁻¹ - s)) * degGamma lam ((lam : ℂ)⁻¹ - s)

end Audit.A3268s33
