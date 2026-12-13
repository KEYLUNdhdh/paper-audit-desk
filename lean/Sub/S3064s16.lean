import Mathlib
import Audit.A3064
import Audit.A3064s16

set_option autoImplicit false

namespace Sub.S3064s16

theorem solution : Audit.A3064.claim_16 ↔ Audit.A3064s16.claim_1 := by
  constructor
  · intro h
    exact False.elim (Audit.A3064.refute_claim_16 h)
  · intro h
    have h1 := h 2 1
    have a : Audit.A3064s16.yOne 2 (2 * 1) = 3 := by
      norm_num [Audit.A3064s16.yOne, Finset.sum_range_succ]
    have b : Audit.A3064s16.yTwo 0 1 = 2 := by
      norm_num [Audit.A3064s16.yTwo, Finset.sum_range_succ]
    have c : Audit.A3064s16.yTwo 1 1 = 0 := by
      norm_num [Audit.A3064s16.yTwo, Finset.sum_range_succ]
    rw [a] at h1
    simp only [show 2 / 2 + 1 = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
    rw [b, c] at h1
    norm_num at h1

end Sub.S3064s16
