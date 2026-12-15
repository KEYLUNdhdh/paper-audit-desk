import Mathlib
import Audit.A3269
import Audit.A3269s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3269s20

theorem solution : Audit.A3269.claim_20 ↔ Audit.A3269s20.claim_1 := by
  constructor
  · intro h
    exfalso
    have h1 := h (ZMod 3) 3 1 (le_refl 1) (by decide)
    have card : Fintype.card (ZMod 3) = 3 := ZMod.card 3
    have e1 : Audit.A3269.numS 1 0 (Audit.A3269.nzS (ZMod 3)) = 0 := by decide
    have e2 : Audit.A3269.numS (1 - 1) 0 (Audit.A3269.nzS (ZMod 3)) = 1 := by decide
    rw [card, e1, e2] at h1
    norm_num at h1
  · intro h
    exfalso
    have h2 := (h (ZMod 2)).2
    have e : (∑ a : {x : ZMod 2 // x ≠ 0}, (a : ZMod 2)) = 1 := by decide
    rw [e] at h2
    exact one_ne_zero h2

end Sub.S3269s20
