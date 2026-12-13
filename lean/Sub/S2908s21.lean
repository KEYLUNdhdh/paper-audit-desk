import Mathlib
import Audit.A2908
import Audit.A2908s21

set_option autoImplicit false

namespace Sub.S2908s21

theorem solution : Audit.A2908.claim_21 ↔ Audit.A2908s21.claim_1 := by
  have hsecond : ¬ Audit.A2908s21.claim_1 := by
    intro h
    have h1 := h 1 1
    have hT01 : Audit.A2908s21.Tcent 0 1 = 0 := by
      norm_num [Audit.A2908s21.Tcent, Finset.sum_range_succ]
    have hT11 : Audit.A2908s21.Tcent 1 1 = 1 := by
      norm_num [Audit.A2908s21.Tcent, Finset.sum_range_succ]
    have hy01 : Audit.A2908s21.y2seq 0 1 = 2 := by
      norm_num [Audit.A2908s21.y2seq, Finset.sum_range_succ]
    have hy11 : Audit.A2908s21.y2seq 1 1 = 0 := by
      norm_num [Audit.A2908s21.y2seq, Finset.sum_range_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
    rw [hT01, hT11, hy01, hy11] at h1
    norm_num at h1
  constructor
  · intro h
    exact absurd h Audit.A2908.refute_claim_21
  · intro h
    exact absurd h hsecond

end Sub.S2908s21
