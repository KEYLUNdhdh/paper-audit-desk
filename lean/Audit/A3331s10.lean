import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s10

noncomputable def degenerateGamma (lam : ℝ) (z : ℂ) : ℂ :=
  (lam : ℂ) ^ (-z) * Complex.Gamma z * Complex.Gamma ((lam : ℂ)⁻¹ - z) / Complex.Gamma ((lam : ℂ)⁻¹)

def claim_1 : Prop :=
  ∀ (lam : ℝ) (z : ℂ), 0 < lam → lam < 1 →
    (∀ k : ℕ, z ≠ -(k : ℂ)) →
    (∀ k : ℕ, z ≠ (lam : ℂ)⁻¹ + (k : ℂ)) →
    degenerateGamma lam z =
      (lam : ℂ) ^ (-z) / (z * ((lam : ℂ)⁻¹ - z)) * (Complex.Gamma ((lam : ℂ)⁻¹))⁻¹ *
        Complex.exp (-(Real.eulerMascheroniConstant : ℂ) / (lam : ℂ)) *
        tprod (fun n : ℕ =>
          Complex.exp (1 / (((n : ℂ) + 1) * (lam : ℂ))) *
            (1 + z / ((n : ℂ) + 1))⁻¹ *
            (1 + ((lam : ℂ)⁻¹ - z) / ((n : ℂ) + 1))⁻¹) ∧
    degenerateGamma lam z =
      (lam : ℂ) ^ (-z) / (z * ((lam : ℂ)⁻¹ - z)) * (Complex.Gamma ((lam : ℂ)⁻¹))⁻¹ *
        tprod (fun n : ℕ =>
          (1 + 1 / ((n : ℂ) + 1)) ^ ((lam : ℂ)⁻¹) *
            (1 + z / ((n : ℂ) + 1))⁻¹ *
            (1 + ((lam : ℂ)⁻¹ - z) / ((n : ℂ) + 1))⁻¹)

end Audit.A3331s10
