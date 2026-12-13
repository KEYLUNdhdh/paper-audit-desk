import Mathlib
import Audit.A2908
import Audit.A2908s19

set_option autoImplicit false

namespace Sub.S2908s19

theorem solution : Audit.A2908.claim_19 ↔ Audit.A2908s19.claim_1 := by
  have hL : ¬ Audit.A2908.claim_19 := Audit.A2908.refute_claim_19
  have hR : ¬ Audit.A2908s19.claim_1 := by
    intro h
    have h1 := h 0 2 1 (by norm_num) one_ne_zero
    have hy12 : Audit.A2908s19.y2 1 2 1 = 0 := by
      norm_num [Audit.A2908s19.y2, Finset.sum_range_succ]
    have hy02 : Audit.A2908s19.y2 0 2 1 = 2 / 3 := by
      norm_num [Audit.A2908s19.y2, Finset.sum_range_succ]
    have hy01 : Audit.A2908s19.y2 0 1 1 = 2 := by
      norm_num [Audit.A2908s19.y2, Finset.sum_range_succ]
    simp only [zero_add, Finset.sum_range_one] at h1
    rw [hy12, hy02, hy01] at h1
    norm_num at h1
  constructor
  · intro h
    exact absurd h hL
  · intro h
    exact absurd h hR

end Sub.S2908s19
