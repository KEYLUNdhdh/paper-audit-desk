import Mathlib
import Audit.A3348
import Audit.A3348s26

set_option autoImplicit false

namespace Sub.S3348s26

theorem solution : Audit.A3348.claim_26 ↔ Audit.A3348s26.claim_1 := by
  constructor
  · intro h p a k hp ha hk
    have h' := h p a k hp (by omega) (by omega)
    constructor
    · simpa [Audit.A3348.rBlockS, Audit.A3348.rTermS] using h'.1
    · simpa [Audit.A3348.rBlockS, Audit.A3348.rTermS] using h'.2
  · intro h p a k hp ha hk
    have h' := h p a k hp (by omega) (by omega)
    constructor
    · simpa [Audit.A3348.rBlockS, Audit.A3348.rTermS] using h'.1
    · simpa [Audit.A3348.rBlockS, Audit.A3348.rTermS] using h'.2

end Sub.S3348s26
