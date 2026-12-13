import Mathlib
import Audit.A2706
import Audit.A2706s20

set_option autoImplicit false

namespace Sub.S2706s20

theorem solution : Audit.A2706.claim_20 ↔ Audit.A2706s20.claim_1 := by
  constructor
  · intro h
    refine ⟨by decide, by decide, by decide, by decide, by decide⟩
  · intro h
    refine ⟨by decide, by decide, by decide⟩

end Sub.S2706s20
