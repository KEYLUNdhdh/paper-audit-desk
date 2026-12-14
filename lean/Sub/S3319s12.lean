import Mathlib
import Audit.A3319
import Audit.A3319s12

set_option autoImplicit false

namespace Sub.S3319s12

theorem solution : Audit.A3319.claim_12 ↔ Audit.A3319s12.claim_1 := by
  constructor
  · intro h n _
    exact h n
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : (0 : ℝ) ^ ((2 : ℝ) / 3) = 0 := Real.zero_rpow (by norm_num)
      simp [h0]
    · exact h n hn

end Sub.S3319s12
