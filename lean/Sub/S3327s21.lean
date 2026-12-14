import Mathlib
import Audit.A3327
import Audit.A3327s21

set_option autoImplicit false

namespace Sub.S3327s21

theorem solution : Audit.A3327.claim_21 ↔ Audit.A3327s21.claim_1 := by
  constructor
  · intro h
    have hz := h (0 : Audit.A3327.Dual3)
    simp at hz
  · intro h
    rcases h with ⟨hB, hR, hC, hCard, hComm, hAssoc, hId, hSelf, hJ⟩
    rcases hJ with ⟨hCf, hOrder⟩
    have hz := hOrder (0 : Audit.A3327s21.V3)
    simp at hz

end Sub.S3327s21
