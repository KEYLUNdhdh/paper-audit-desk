import Mathlib
import Audit.A2908
import Audit.A2908s27

set_option autoImplicit false

namespace Sub.S2908s27

theorem solution : Audit.A2908.claim_27 ↔ Audit.A2908s27.claim_1 := by
  constructor
  · intro h
    exfalso
    exact Audit.A2908.refute_claim_27 h
  · intro h
    exfalso
    have h1 := h 1 1 2 (by norm_num)
    norm_num [Audit.A2908s27.y2num, Audit.A2908s27.eulerNegPoly, Finset.sum_range_succ] at h1

end Sub.S2908s27
