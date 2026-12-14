import Mathlib
import Audit.A3348
import Audit.A3348s97

set_option autoImplicit false

namespace Sub.S3348s97

theorem solution : Audit.A3348.claim_97 ↔ Audit.A3348s97.claim_1 := by
  constructor
  · intro h
    exfalso
    have h2 := h (ZMod 2) (0 : ZMod 2) 0 (by rw [ZMod.card]; norm_num)
    rw [ZMod.card] at h2
    have h3 : Audit.A3348.numS 1 (0 : ZMod 2) (Audit.A3348.fullS (ZMod 2)) = 1 := by
      decide
    have h4 : Audit.A3348.numS 2 (0 : ZMod 2) (Audit.A3348.fullS (ZMod 2)) = 0 := by
      decide
    have h5 : Audit.A3348.numS 1 (0 : ZMod 2) (Audit.A3348.fullS (ZMod 2))
        = Audit.A3348.numS 2 (0 : ZMod 2) (Audit.A3348.fullS (ZMod 2)) := h2
    rw [h3, h4] at h5
    exact Nat.one_ne_zero h5
  · intro h
    exfalso
    have h2 := h 2 2 1 (0 : Fin 2) ⟨Nat.prime_two, by norm_num⟩ (fun k _ => k)
    have h3 := h2.2 1 (le_refl 1) (by norm_num)
    norm_num at h3

end Sub.S3348s97
