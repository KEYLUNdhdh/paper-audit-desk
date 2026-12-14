import Mathlib
import Audit.A3319
import Audit.A3319s7

set_option autoImplicit false

namespace Sub.S3319s7

theorem solution : Audit.A3319.claim_7 ↔ Audit.A3319s7.claim_1 := by
  constructor
  · intro _ n i K _ _ h
    have e : i * K + (n - i * K + K) = n + K := by omega
    unfold Audit.A3319s7.f
    rw [e]
  · intro _ n i K h
    rw [Nat.add_sub_cancel' h]

end Sub.S3319s7
