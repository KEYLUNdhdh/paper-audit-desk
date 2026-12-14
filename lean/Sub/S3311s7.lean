import Mathlib
import Audit.A3311
import Audit.A3311s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3311s7

theorem solution : Audit.A3311.claim_7 ↔ Audit.A3311s7.claim_1 := by
  have h7 : Audit.A3311.claim_7 := by
    intro x y
    simp [Audit.A3311.chiB, Audit.A3311.S23B, Finset.sum_insert] <;> ring
  constructor
  · intro _
    refine ⟨rfl, ?_⟩
    intro x y _ _
    simp [Audit.A3311s7.characteristicPolynomial23, Audit.A3311s7.stepSet23,
      Finset.sum_insert, div_eq_mul_inv] <;> ring
  · intro _; exact h7

end Sub.S3311s7
