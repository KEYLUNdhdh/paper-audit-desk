import Mathlib
import Audit.A3539
import Audit.A3539s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3539s9

theorem solution : Audit.A3539.claim_9 ↔ Audit.A3539s9.claim_1 := by
  constructor
  · intro _
    intro K _ _ m n M hm hn a ha
    have h := Audit.A3539.prove_claim_9 K m n a hm hn
    rw [ha] at h
    exact h
  · intro _
    exact Audit.A3539.prove_claim_9

end Sub.S3539s9
