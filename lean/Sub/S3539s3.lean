import Mathlib
import Audit.A3539
import Audit.A3539s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3539s3

theorem solution : Audit.A3539.claim_3 ↔ Audit.A3539s3.claim_1 := by
  constructor
  · intro _ q K _ _ _ _ r m n hr hm hn
    have hEq := Audit.A3539.prove_claim_3 K r m n hr (by omega) (by omega)
    first
      | exact hEq
      | simpa [Audit.A3539s3.PhiOver] using hEq
  · intro _
    exact Audit.A3539.prove_claim_3

end Sub.S3539s3
