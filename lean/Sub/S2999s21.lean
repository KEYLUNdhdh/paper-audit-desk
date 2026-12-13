import Mathlib
import Audit.A2999
import Audit.A2999s21

set_option autoImplicit false

namespace Sub.S2999s21

theorem solution : Audit.A2999.claim_21 ↔ Audit.A2999s21.claim_1 := by
  constructor
  · intro h
    exfalso
    exact Audit.A2999.refute_claim_21 h
  · intro h
    exfalso
    obtain ⟨_, _, _, _, _, _, _, _, _, hlast⟩ := h
    have h0 := hlast (0 : Audit.A2999s21.V3)
    rw [addOrderOf_zero] at h0
    norm_num at h0

end Sub.S2999s21
