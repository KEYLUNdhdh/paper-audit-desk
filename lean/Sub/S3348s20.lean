import Mathlib
import Audit.A3348
import Audit.A3348s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3348s20

theorem solution : Audit.A3348.claim_20 ↔ Audit.A3348s20.claim_1 := by
  have h1 : ¬ Audit.A3348s20.claim_1 := by
    intro h
    have h2 := (h (ZMod 2)).2
    revert h2
    decide
  have h2 : ¬ Audit.A3348.claim_20 := by
    intro h
    have key := h (ZMod 3) 3 1 (by norm_num) (by
      have hc : Fintype.card (ZMod 3) = 3 := ZMod.card 3
      omega)
    have hc : Fintype.card (ZMod 3) = 3 := ZMod.card 3
    rw [hc] at key
    have hnz : Audit.A3348.nzS (ZMod 3) = {1, 2} := by
      have hfull : Audit.A3348.fullS (ZMod 3) = {0, 1, 2} := by decide
      have h0 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
      unfold Audit.A3348.nzS
      rw [hfull]
      exact Finset.erase_insert h0
    have hnum1 : Audit.A3348.numS 1 0 (Audit.A3348.nzS (ZMod 3)) = 0 := by
      unfold Audit.A3348.numS Audit.A3348.subsetsS
      rw [hnz]
      decide
    have hnum0 : Audit.A3348.numS (1 - 1) 0 (Audit.A3348.nzS (ZMod 3)) = 1 := by
      unfold Audit.A3348.numS Audit.A3348.subsetsS
      rw [hnz]
      decide
    rw [hnum1, hnum0] at key
    norm_num at key
  constructor
  · intro h
    exact absurd h h2
  · intro h
    exact absurd h h1

end Sub.S3348s20
