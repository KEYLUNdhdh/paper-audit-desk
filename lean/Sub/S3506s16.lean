import Mathlib
import Audit.A3506
import Audit.A3506s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3506s16

theorem solution : Audit.A3506.claim_16 ↔ Audit.A3506s16.claim_1 := by
  constructor
  · intro h x m hx0 hx1
    have h2 := h x m (by linarith)
    simpa only [neg_mul] using h2
  · intro h x m hx
    have hx1 : x ≤ 1 := by linarith
    by_cases hx0 : 0 ≤ x
    · have h2 := h x m hx0 hx1
      simpa only [neg_mul] using h2
    · push_neg at hx0
      have hbase : 1 - x ≤ Real.exp (-x) := by
        have h3 := Real.add_one_le_exp (-x)
        linarith
      have h4 : (1 - x) ^ m ≤ (Real.exp (-x)) ^ m :=
        pow_le_pow_left₀ hx hbase m
      have h5 : (Real.exp (-x)) ^ m = Real.exp (-((m : ℝ) * x)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [h5] at h4
      exact h4

end Sub.S3506s16
