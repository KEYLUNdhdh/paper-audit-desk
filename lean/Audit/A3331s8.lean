import Mathlib

set_option autoImplicit false

namespace Audit.A3331s8

noncomputable def degenerateGamma (lam : ℝ) (s : ℂ) : ℂ :=
  (lam : ℂ) ^ (-s) * Complex.Gamma s * Complex.Gamma ((lam : ℂ)⁻¹ - s) / Complex.Gamma ((lam : ℂ)⁻¹)

def claim_1 : Prop :=
  (∀ (k : ℕ) (lam : ℝ), 0 < lam → lam < 1 / (k : ℝ) →
    degenerateGamma lam (k : ℂ) =
      ((Nat.factorial (k - 1) : ℂ)) / ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℂ) * (lam : ℂ))) ∧
  (∀ (lam : ℝ), 0 < lam → lam < 1 →
    degenerateGamma lam 1 =
      (lam : ℂ)⁻¹ * (Complex.Gamma 1 * Complex.Gamma ((lam : ℂ)⁻¹ - 1) / Complex.Gamma ((lam : ℂ)⁻¹)) ∧
    (lam : ℂ)⁻¹ * (Complex.Gamma 1 * Complex.Gamma ((lam : ℂ)⁻¹ - 1) / Complex.Gamma ((lam : ℂ)⁻¹)) =
      1 / ((lam : ℂ) * ((lam : ℂ)⁻¹ - 1)) ∧
    1 / ((lam : ℂ) * ((lam : ℂ)⁻¹ - 1)) = 1 / (1 - (lam : ℂ)))

end Audit.A3331s8
