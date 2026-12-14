import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s12

noncomputable def degGamma (lam : ℝ) (s : ℂ) : ℂ :=
  (lam : ℂ) ^ (-s) * Complex.Gamma s * Complex.Gamma ((lam : ℂ)⁻¹ - s) / Complex.Gamma (lam : ℂ)⁻¹

def claim_1 : Prop :=
  ∀ (k : ℕ) (lam : ℝ) (s : ℂ),
    0 < lam → lam < 1 / ((k : ℝ) + 1) →
    (k : ℝ) < s.re → s.re < (1 - lam) / lam →
    degGamma lam (s + 1) =
      (∏ i ∈ Finset.range (k + 1), (s - (i : ℂ))) /
        ((∏ j ∈ Finset.Ico 1 (k + 1), ((1 : ℂ) - (j : ℂ) * (lam : ℂ))) *
          ((1 : ℂ) - ((k : ℂ) + 1) * (lam : ℂ)) ^ (s - (k : ℂ) + 1)) *
        degGamma (lam / (1 - ((k : ℝ) + 1) * lam)) (s - (k : ℂ))

end Audit.A3331s12
