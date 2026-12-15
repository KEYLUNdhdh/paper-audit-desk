import Mathlib
import Audit.A3922
import Audit.A3922s97

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3922s97

theorem solution : Audit.A3922.claim_97 ↔ Audit.A3922s97.claim_1 := by
  constructor
  · intro h
    exfalso
    have h0 := h (ZMod 2) 0 0 (by decide)
    have hnum : Audit.A3922.numS 1 0 (Audit.A3922.fullS (ZMod 2))
        ≠ Audit.A3922.numS 2 0 (Audit.A3922.fullS (ZMod 2)) := by decide
    exact hnum h0
  · intro h
    exfalso
    have hz := (h (ZMod 2)).2
    have hne : (∑ a : {x : ZMod 2 // x ≠ 0}, (a : ZMod 2)) ≠ 0 := by decide
    exact hne hz

end Sub.S3922s97
