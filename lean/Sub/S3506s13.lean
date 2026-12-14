import Mathlib
import Audit.A3506
import Audit.A3506s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3506s13

theorem solution : Audit.A3506.claim_13 ↔ Audit.A3506s13.claim_1 := by
  constructor
  · intro h p p' hp hp1 hp' hp'1 heq
    have hsqrt : Real.sqrt (1 - p) = 1 - p' := by
      rw [heq]
      exact Real.sqrt_sq (by linarith)
    have h2 := h p (le_of_lt hp) (le_of_lt hp1)
    rw [hsqrt] at h2
    linarith
  · intro h p hp0 hp1
    rcases eq_or_lt_of_le hp0 with h0 | h0
    · subst h0
      simp
    · rcases eq_or_lt_of_le hp1 with h1 | h1
      · subst h1
        simp only [sub_self, Real.sqrt_zero, sub_zero]
        norm_num
      · have h2 : (0 : ℝ) < 1 - p := by linarith
        have h3 : 1 - p < 1 := by linarith
        have hs0 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr h2
        have hs1 : Real.sqrt (1 - p) < 1 := by
          have hlt := Real.sqrt_lt_sqrt (le_of_lt h2) h3
          rwa [Real.sqrt_one] at hlt
        have hsq : (1 - (1 - Real.sqrt (1 - p))) ^ 2 = 1 - p := by
          rw [sub_sub_cancel]
          exact Real.sq_sqrt (le_of_lt h2)
        have hres := h p (1 - Real.sqrt (1 - p)) h0 h1 (by linarith) (by linarith) hsq.symm
        linarith

end Sub.S3506s13
