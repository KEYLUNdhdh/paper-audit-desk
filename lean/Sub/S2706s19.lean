import Mathlib
import Audit.A2706
import Audit.A2706s19

set_option autoImplicit false

namespace Sub.S2706s19

theorem solution : Audit.A2706.claim_19 ↔ Audit.A2706s19.claim_1 := by
  constructor
  · intro _
    norm_num [Audit.A2706s19.claim_1, Audit.A2706s19.gaussian13Rows, Audit.A2706s19.gaussian13Columns, Audit.A2706s19.steinerBlockCount, Audit.A2706s19.gaussian32]
  · intro _
    norm_num [Audit.A2706.claim_19, Audit.A2706.gaussBinom, Finset.prod_range_succ]

end Sub.S2706s19
