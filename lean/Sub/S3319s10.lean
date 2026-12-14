import Mathlib
import Audit.A3319
import Audit.A3319s10

set_option autoImplicit false

namespace Sub.S3319s10

theorem solution : Audit.A3319.claim_10 ↔ Audit.A3319s10.claim_1 := by
  constructor
  · intro h n hn
    exact h n
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_le _
    · exact h n hn

end Sub.S3319s10
