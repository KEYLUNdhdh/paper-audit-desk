import Mathlib
import Audit.A3408
import Audit.A3408s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3408s1

theorem solution : Audit.A3408.claim_1 ↔ Audit.A3408s1.claim_1 := by
  unfold Audit.A3408.claim_1 Audit.A3408s1.claim_1
  constructor
  · intro h f hf H hH
    have hh := h f hf H hH
    simp only [Audit.A3408s1.shortSum, Audit.A3408s1.eChar, Audit.A3408s1.corrSum, starRingEnd_apply, mul_assoc] at hh ⊢
    rw [intervalIntegral.integral_of_le zero_le_one] at hh
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact hh
  · intro h f hf H hH
    have hh := h f hf H hH
    simp only [Audit.A3408s1.shortSum, Audit.A3408s1.eChar, Audit.A3408s1.corrSum, starRingEnd_apply, mul_assoc] at hh ⊢
    rw [intervalIntegral.integral_of_le zero_le_one]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc] at hh
    exact hh

end Sub.S3408s1
