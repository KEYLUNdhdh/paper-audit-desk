import Mathlib
import Audit.A2892
import Audit.A2892s54

set_option autoImplicit false

namespace Sub.S2892s54

theorem solution : Audit.A2892.claim_54 ↔ Audit.A2892s54.claim_1 := by
  apply iff_of_false
  · intro h
    have h1 := h.1 0
    simp [Audit.A2892.maTF, Audit.A2892.maFourth, Audit.A2892.maConv,
      Audit.A2892.maThetaC, Audit.A2892.maDelta] at h1
  · intro h
    have h1 := h.2.2.1 0
    norm_num [Audit.A2892s54.theta3FourthPlusTheta4FourthCoefficient] at h1

end Sub.S2892s54
