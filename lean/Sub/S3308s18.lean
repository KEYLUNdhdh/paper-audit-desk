import Mathlib
import Audit.A3308
import Audit.A3308s18

set_option autoImplicit false

namespace Sub.S3308s18

theorem solution : Audit.A3308.claim_18 ↔ Audit.A3308s18.claim_1 := by
  constructor
  · intro h
    exfalso
    have h1 := h 1 1 (fun _ _ => (1 : ℝ)) (fun _ _ => one_pos)
    rw [show Audit.A3308.productR (fun _ _ => (1 : ℝ)) 2 (fun a => a ^ a) = 1 from by
      simp [Audit.A3308.productR, Audit.A3308.rowMass, Audit.A3308.colMass]] at h1
    exact lt_irrefl 1 h1
  · intro h
    exfalso
    have h1 := h 1 1 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ _ => (1 : ℝ))
      (fun _ => one_pos) (fun _ => one_pos) (fun _ _ => one_pos)
      (fun _ => by simp) (fun _ => by simp)
    norm_num at h1

end Sub.S3308s18
