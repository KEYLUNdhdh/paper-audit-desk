import Mathlib
import Audit.A2583
import Audit.A2583s3

set_option autoImplicit false

namespace Sub.S2583s3

theorem solution : Audit.A2583.claim_3 ↔ Audit.A2583s3.claim_1 := by
  constructor
  · intro _ q K _ _ _ _ r m n hr hm hn
    have hEq := Audit.A2583.prove_claim_3 K r m n hr (by omega) (by omega)
    first
      | exact hEq
      | simpa [Audit.A2583s3.PhiOver] using hEq
  · intro _
    exact Audit.A2583.prove_claim_3

end Sub.S2583s3
