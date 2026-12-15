import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s20

open Filter

noncomputable def GammaLam (lam : ℝ) (z : ℂ) : ℂ :=
  (lam : ℂ) ^ (-z) * Complex.Gamma z * Complex.Gamma ((lam : ℂ)⁻¹ - z) / Complex.Gamma ((lam : ℂ)⁻¹)

noncomputable def harmonicSum (m : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 m, (1 : ℂ) / (n : ℂ)

noncomputable def expFactor (lam : ℝ) (m : ℕ) : ℂ :=
  Complex.exp (((lam : ℂ)⁻¹) * (harmonicSum m - Complex.log (m : ℂ)))

noncomputable def prodExp (lam : ℝ) (z : ℂ) (m : ℕ) : ℂ :=
  ∏ n ∈ Finset.Icc 1 m, Complex.exp (-(1 / ((n : ℂ) * (lam : ℂ)))) * (1 + z / (n : ℂ)) * (1 + (((lam : ℂ)⁻¹) - z) / (n : ℂ))

noncomputable def prodThirdA (lam : ℝ) (m : ℕ) : ℂ :=
  ∏ n ∈ Finset.Icc 1 (m - 1), (1 + (1 : ℂ) / (n : ℂ)) ^ (-((lam : ℂ)⁻¹))

noncomputable def prodThirdB (lam : ℝ) (z : ℂ) (m : ℕ) : ℂ :=
  ∏ n ∈ Finset.Icc 1 m, (1 + z / (n : ℂ)) * (1 + (((lam : ℂ)⁻¹) - z) / (n : ℂ))

noncomputable def prodInfFactor (lam : ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  (1 + (1 : ℂ) / ((k : ℂ) + 1)) ^ (-((lam : ℂ)⁻¹)) * (1 + z / ((k : ℂ) + 1)) * (1 + (((lam : ℂ)⁻¹) - z) / ((k : ℂ) + 1))

def claim_1 : Prop :=
  ∀ (lam : ℝ) (z : ℂ), 0 < lam → lam < 1 →
    (∀ n : ℕ, z ≠ -(n : ℂ)) → (∀ n : ℕ, z ≠ ((lam : ℂ)⁻¹ + (n : ℂ))) →
    ((GammaLam lam z)⁻¹ =
      (lam : ℂ) ^ z * Complex.Gamma ((lam : ℂ)⁻¹) * z * (((lam : ℂ)⁻¹) - z) *
        Filter.limUnder Filter.atTop (expFactor lam) *
        Filter.limUnder Filter.atTop (prodExp lam z)) ∧
    ((lam : ℂ) ^ z * Complex.Gamma ((lam : ℂ)⁻¹) * z * (((lam : ℂ)⁻¹) - z) *
        Filter.limUnder Filter.atTop (expFactor lam) *
        Filter.limUnder Filter.atTop (prodExp lam z) =
      (lam : ℂ) ^ z * z * (((lam : ℂ)⁻¹) - z) * Complex.Gamma ((lam : ℂ)⁻¹) *
        Filter.limUnder Filter.atTop (fun m : ℕ => prodThirdA lam m * prodThirdB lam z m)) ∧
    ((lam : ℂ) ^ z * z * (((lam : ℂ)⁻¹) - z) * Complex.Gamma ((lam : ℂ)⁻¹) *
        Filter.limUnder Filter.atTop (fun m : ℕ => prodThirdA lam m * prodThirdB lam z m) =
      (lam : ℂ) ^ z * z * (((lam : ℂ)⁻¹) - z) * Complex.Gamma ((lam : ℂ)⁻¹) *
        ∏' k : ℕ, prodInfFactor lam z k)

end Audit.A3331s20
