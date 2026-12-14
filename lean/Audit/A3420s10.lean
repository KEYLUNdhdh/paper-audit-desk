import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s10

noncomputable def lambdaDiamond (k₁ k₂ k₃ : ℝ) : ℝ :=
  (1 / 4) * (1 + (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃))

noncomputable def lambdaFcc (k₁ k₂ k₃ : ℝ) : ℝ :=
  (1 / 3) * (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃)

noncomputable def watsonDiamond : ℝ :=
  (1 / (2 * Real.pi) ^ 3) * ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi, (1 - lambdaDiamond k₁ k₂ k₃)⁻¹

noncomputable def watsonFcc : ℝ :=
  (1 / (2 * Real.pi) ^ 3) * ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi, (1 - lambdaFcc k₁ k₂ k₃)⁻¹

def claim_1 : Prop :=
  watsonDiamond = 3 / Real.pi ^ 3 * (Real.Gamma (1 / 3)) ^ 6 ∧ watsonDiamond = 4 / 3 * watsonFcc

end Audit.A3420s10
