import Mathlib
import Audit.A3064
import Audit.A3064s20

set_option autoImplicit false

namespace Sub.S3064s20

theorem solution : Audit.A3064.claim_20 ↔ Audit.A3064s20.claim_1 := by
  have hfalse : ¬ Audit.A3064s20.claim_1 := by
    intro h
    have h1 := h 2 1 1 0 (by norm_num)
    rw [deriv_const] at h1
    have hy21 : Audit.A3064s20.y2num 2 1 1 = 1 := by
      norm_num [Audit.A3064s20.y2num, Finset.sum_range_succ]
    have hy20 : Audit.A3064s20.y2num 2 0 1 = 0 := by
      norm_num [Audit.A3064s20.y2num, Finset.sum_range_succ]
    rw [hy21, hy20] at h1
    norm_num at h1
  constructor
  · intro h
    exfalso
    exact Audit.A3064.refute_claim_20 h
  · intro h
    exfalso
    exact hfalse h

end Sub.S3064s20
