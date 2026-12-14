import Mathlib
import Audit.A3587
import Audit.A3587s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3587s20

theorem solution : Audit.A3587.claim_20 ↔ Audit.A3587s20.claim_1 := by
  classical
  constructor
  · intro h
    exfalso
    have h1 := h 2 0 1 (by decide) 1 (by norm_num)
    have h2 := h 2 0 1 (by decide) 2 (by norm_num)
    have key : ∀ w : Audit.A3587.Toss 2,
        Audit.A3587.adjT w (0 : Fin 2) (1 : Fin 2) ^ (2 * 1)
          = Audit.A3587.adjT w (0 : Fin 2) (1 : Fin 2) ^ (2 * 2) := by
      intro w
      have hadj : Audit.A3587.adjT w (0 : Fin 2) (1 : Fin 2)
          = if (Audit.A3587.graphOf w).Adj (0 : Fin 2) (1 : Fin 2)
            then (1 : ℝ) else 0 := rfl
      by_cases hlink : (Audit.A3587.graphOf w).Adj (0 : Fin 2) (1 : Fin 2)
      · rw [hadj, if_pos hlink]
        norm_num
      · rw [hadj, if_neg hlink]
        norm_num
    have hfun : (fun w : Audit.A3587.Toss 2 =>
        Audit.A3587.adjT w (0 : Fin 2) (1 : Fin 2) ^ (2 * 1))
        = (fun w : Audit.A3587.Toss 2 =>
        Audit.A3587.adjT w (0 : Fin 2) (1 : Fin 2) ^ (2 * 2)) := funext key
    rw [hfun] at h1
    rw [h1] at h2
    norm_num at h2
  · intro h
    exfalso
    have h1 := h 2 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h1

end Sub.S3587s20
