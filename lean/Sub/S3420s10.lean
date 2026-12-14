import Mathlib
import Audit.A3420
import Audit.A3420s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3420s10

theorem solution : Audit.A3420.claim_10 ↔ Audit.A3420s10.claim_1 := by
  have hpt : ∀ k₁ k₂ k₃ : ℝ,
      (1 - Audit.A3420s10.lambdaDiamond k₁ k₂ k₃)⁻¹
        = (4 / 3) * (1 - Audit.A3420s10.lambdaFcc k₁ k₂ k₃)⁻¹ := by
    intro k₁ k₂ k₃
    have e1 : (1 : ℝ) - Audit.A3420s10.lambdaDiamond k₁ k₂ k₃
        = (3 - (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃
            + Real.cos k₁ * Real.cos k₃)) / 4 := by
      unfold Audit.A3420s10.lambdaDiamond
      ring
    have e2 : (1 : ℝ) - Audit.A3420s10.lambdaFcc k₁ k₂ k₃
        = (3 - (Real.cos k₁ * Real.cos k₂ + Real.cos k₂ * Real.cos k₃
            + Real.cos k₁ * Real.cos k₃)) / 3 := by
      unfold Audit.A3420s10.lambdaFcc
      ring
    rw [e1, e2, inv_div, inv_div, div_mul_div_comm, mul_comm (4 : ℝ) 3,
      mul_div_mul_left _ _ (show (3 : ℝ) ≠ 0 by norm_num)]
  have key : Audit.A3420s10.watsonDiamond
      = 4 / 3 * Audit.A3420s10.watsonFcc := by
    have h3 : ∀ k₁ k₂ : ℝ,
        (∫ k₃ in (-Real.pi)..Real.pi,
          (1 - Audit.A3420s10.lambdaDiamond k₁ k₂ k₃)⁻¹)
          = (4 / 3) * ∫ k₃ in (-Real.pi)..Real.pi,
            (1 - Audit.A3420s10.lambdaFcc k₁ k₂ k₃)⁻¹ := by
      intro k₁ k₂
      rw [intervalIntegral.integral_congr (fun k₃ _ => hpt k₁ k₂ k₃),
        intervalIntegral.integral_const_mul]
    have h2 : ∀ k₁ : ℝ,
        (∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
          (1 - Audit.A3420s10.lambdaDiamond k₁ k₂ k₃)⁻¹)
          = (4 / 3) * ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
            (1 - Audit.A3420s10.lambdaFcc k₁ k₂ k₃)⁻¹ := by
      intro k₁
      rw [intervalIntegral.integral_congr (fun k₂ _ => h3 k₁ k₂),
        intervalIntegral.integral_const_mul]
    have h1 :
        (∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
          ∫ k₃ in (-Real.pi)..Real.pi,
            (1 - Audit.A3420s10.lambdaDiamond k₁ k₂ k₃)⁻¹)
          = (4 / 3) * ∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
            ∫ k₃ in (-Real.pi)..Real.pi,
              (1 - Audit.A3420s10.lambdaFcc k₁ k₂ k₃)⁻¹ := by
      rw [intervalIntegral.integral_congr (fun k₁ _ => h2 k₁),
        intervalIntegral.integral_const_mul]
    unfold Audit.A3420s10.watsonDiamond Audit.A3420s10.watsonFcc
    rw [h1]
    ring
  constructor
  · intro h
    exact ⟨h, key⟩
  · intro h
    exact h.1

end Sub.S3420s10
