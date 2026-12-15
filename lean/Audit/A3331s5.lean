import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s5

noncomputable def degGamma (lam : ℝ) (s : ℂ) : ℂ :=
  (lam : ℂ) ^ (-s) * Complex.Gamma s * Complex.Gamma (1 / (lam : ℂ) - s) / Complex.Gamma (1 / (lam : ℂ))
noncomputable def degBeta (alpha beta : ℂ) : ℂ :=
  Complex.Gamma alpha * Complex.Gamma beta / Complex.Gamma (alpha + beta)
def claim_1 : Prop :=
  ∀ (lam : ℝ) (s : ℂ), 0 < lam → lam < 1 →
    (∀ n : ℕ, s ≠ (-(n : ℂ))) → (∀ n : ℕ, s ≠ (1 / (lam : ℂ) + (n : ℂ))) →
    degGamma lam s = (lam : ℂ) ^ (-s) * Complex.Gamma s * Complex.Gamma (1 / (lam : ℂ) - s) / Complex.Gamma (1 / (lam : ℂ)) ∧
    degGamma lam s = (lam : ℂ) ^ (-s) * degBeta s (1 / (lam : ℂ) - s) ∧
    (lam : ℂ) ^ s * degGamma lam s = (lam : ℂ) ^ (1 / (lam : ℂ) - s) * degGamma lam (1 / (lam : ℂ) - s)

end Audit.A3331s5
