import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s8

noncomputable def GammaLam (lam : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (1 + (lam : ℂ) * (t : ℂ)) ^ (-(1 / (lam : ℂ))) * (t : ℂ) ^ (s - 1)

def claim_1 : Prop :=
  (∀ (lam : ℝ) (k : ℕ), 0 < lam → lam < 1 → 0 < k → lam < 1 / (k : ℝ) →
    GammaLam lam (k : ℂ) =
      ((Nat.factorial (k - 1) : ℕ) : ℂ) /
        (∏ j ∈ Finset.Icc 1 k, (1 - (j : ℂ) * (lam : ℂ)))) ∧
  (∀ (lam : ℝ), 0 < lam → lam < 1 →
    GammaLam lam 1 =
      (1 / (lam : ℂ)) * Complex.Gamma 1 *
        Complex.Gamma ((1 / (lam : ℂ)) - 1) / Complex.Gamma (1 / (lam : ℂ)) ∧
    GammaLam lam 1 = (1 / (lam : ℂ)) * Complex.Gamma 1 *
        Complex.Gamma ((1 / (lam : ℂ)) - 1) / Complex.Gamma (1 / (lam : ℂ)) ∧
    (1 / (lam : ℂ)) * Complex.Gamma 1 *
        Complex.Gamma ((1 / (lam : ℂ)) - 1) / Complex.Gamma (1 / (lam : ℂ)) =
      1 / ((lam : ℂ) * ((1 / (lam : ℂ)) - 1)) ∧
    1 / ((lam : ℂ) * ((1 / (lam : ℂ)) - 1)) = 1 / (1 - (lam : ℂ)))

end Audit.A3331s8
