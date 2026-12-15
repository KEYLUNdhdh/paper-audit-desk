import Mathlib
import Audit.A3818
import Audit.A3818s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3818s18

theorem solution : Audit.A3818.claim_18 ↔ Audit.A3818s18.claim_1 := by
  apply iff_of_false
  · intro h
    have h0 := h 0 (fun i => i.elim0) 1
    have h1 := congrFun (congrFun h0 (fun i => i.elim0)) (fun i => i.elim0)
    simp [Audit.A3818.haahTensorPauli, Matrix.mul_apply] at h1
    norm_num at h1
  · intro h
    have h0 := (h 0 (0, 0, 1) (0, 0, 1)).2
    have h1 : (Audit.A3818s18.mulOp 0 (0, 0, 1) (0, 0, 1)).2.2 = (0 : ZMod 4) := by
      rw [h0]
    have h2 : (Audit.A3818s18.mulOp 0 (0, 0, 1) (0, 0, 1)).2.2 = (2 : ZMod 4) := by
      decide
    rw [h2] at h1
    exact absurd h1 (by decide)

end Sub.S3818s18
