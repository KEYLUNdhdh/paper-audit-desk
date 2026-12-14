import Mathlib

set_option autoImplicit false

namespace Audit.A3331s10

open Finset Complex

noncomputable def GammaLam (lam : ℝ) (s : ℂ) : ℂ :=
  (lam : ℂ) ^ (-s) * Complex.Gamma s * Complex.Gamma ((lam : ℂ)⁻¹ - s) / Complex.Gamma ((lam : ℂ)⁻¹)

def claim_1 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
  ∀ k : ℕ, 0 < k →
    GammaLam lam ((k : ℂ) + 1) =
      (k : ℂ) / (1 - (lam : ℂ) * ((k : ℂ) + 1)) * GammaLam lam (k : ℂ) ∧
    GammaLam lam ((k : ℂ) + 1) =
      (k : ℂ) * ((k : ℂ) - 1) / ((1 - (lam : ℂ) * ((k : ℂ) + 1)) * (1 - (lam : ℂ) * (k : ℂ))) *
        GammaLam lam ((k : ℂ) - 1) ∧
    GammaLam lam ((k : ℂ) + 1) =
      ((∏ j ∈ Finset.Icc (1 : ℕ) k, (j : ℂ)) /
        (∏ j ∈ Finset.Icc (2 : ℕ) (k + 1), (1 - (j : ℂ) * (lam : ℂ)))) * GammaLam lam 1

end Audit.A3331s10
