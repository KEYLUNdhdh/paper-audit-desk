import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s3

noncomputable def degExpInv (lam : ℝ) (t : ℝ) : ℂ :=
  ((1 + lam * t : ℝ) : ℂ) ^ ((-(1 / lam) : ℝ) : ℂ)

noncomputable def degGamma (lam : ℝ) (s : ℂ) : ℂ :=
  ∫ t : ℝ in Set.Ioi 0, ((1 + lam * t : ℝ) : ℂ) ^ ((-(1 / lam) : ℝ) : ℂ) * ((t : ℂ) ^ (s - 1))

noncomputable def betaFun (a b : ℂ) : ℂ :=
  ∫ t : ℝ in Set.Ioi 0, ((t : ℂ) ^ (a - 1)) / (((1 + t : ℝ) : ℂ) ^ (a + b))

def claim_1 : Prop :=
  ∀ (lam : ℝ) (s : ℂ), 0 < lam → lam < 1 → 0 < s.re → s.re < 1 / lam →
    (degGamma lam s =
      (∫ t : ℝ in Set.Ioi 0, degExpInv lam t * ((t : ℂ) ^ (s - 1))) ∧
     degGamma lam s =
      (∫ t : ℝ in Set.Ioi 0, ((1 + lam * t : ℝ) : ℂ) ^ ((-(1 / lam) : ℝ) : ℂ) * ((t : ℂ) ^ (s - 1)))) ∧
    (degGamma lam s =
      ((lam : ℂ) ^ (-s)) * (∫ t : ℝ in Set.Ioi 0, ((t : ℂ) ^ (s - 1)) / (((1 + t : ℝ) : ℂ) ^ (((1 / lam) : ℝ) : ℂ))) ∧
     degGamma lam s =
      ((lam : ℂ) ^ (-s)) * betaFun s ((((1 / lam) : ℝ) : ℂ) - s) ∧
     degGamma lam s =
      ((lam : ℂ) ^ (-s)) * (Complex.Gamma s * Complex.Gamma ((((1 / lam) : ℝ) : ℂ) - s) / Complex.Gamma (((1 / lam) : ℝ) : ℂ))) ∧
    (((lam : ℂ) ^ s) * degGamma lam s =
      (∫ t : ℝ in Set.Ioi 0, ((t : ℂ) ^ (s - 1)) * (((1 + t : ℝ) : ℂ) ^ ((-(1 / lam) : ℝ) : ℂ))))

end Audit.A3331s3
