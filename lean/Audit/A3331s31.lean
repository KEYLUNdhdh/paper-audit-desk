import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s31

noncomputable def GammaLam (lam : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (1 + (lam : ℂ) * (t : ℂ)) ^ (-(1 / (lam : ℂ))) * (t : ℂ) ^ (s - 1)

noncomputable def HankelIntegral (lam : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Iic (0 : ℝ), (t : ℂ) ^ (s - 1) / (1 - (t : ℂ)) ^ ((1 : ℂ) / (lam : ℂ))

def claim_1 : Prop :=
  ∀ (lam : ℝ) (s : ℂ), 0 < lam → lam < 1 → 0 < Complex.re s → Complex.re s < 1 / lam →
    (lam : ℂ) ^ s * GammaLam lam s =
      (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (1 + (t : ℂ)) ^ (-((1 : ℂ) / (lam : ℂ)))) ∧
    (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (1 + (t : ℂ)) ^ (-((1 : ℂ) / (lam : ℂ)))) =
      (1 / (2 * Complex.I * Complex.sin (Real.pi * s))) * HankelIntegral lam s

end Audit.A3331s31
