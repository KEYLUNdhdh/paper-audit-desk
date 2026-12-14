import Mathlib
import Audit.A3348
import Audit.A3348s98

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s98

theorem solution : Audit.A3348.claim_98 ↔ Audit.A3348s98.claim_1 := by
  constructor
  · intro h98
    exfalso
    have h := h98 (ZMod 3) (1 : ZMod 3)
    have e1 : Audit.A3348.numS 1 (1 : ZMod 3) (Audit.A3348.nzS (ZMod 3)) = 1 := by
      decide
    have e2 : Audit.A3348.numS 2 (1 : ZMod 3) (Audit.A3348.nzS (ZMod 3)) = 0 := by
      decide
    have hcard : Fintype.card (ZMod 3) = 3 := by simp
    unfold Audit.A3348.listedSymmetryS at h
    rw [hcard] at h
    have h0 := h 0 (by norm_num)
    dsimp only at h0
    rw [e1, e2] at h0
    exact absurd h0 (by norm_num)
  · intro h1
    exfalso
    have h := h1 4 2 2 (0 : Fin 4) ⟨Nat.prime_two, by norm_num⟩ (fun k _ => k)
    have hs := h.2 1 (by norm_num) (by norm_num)
    norm_num at hs

end Sub.S3348s98
