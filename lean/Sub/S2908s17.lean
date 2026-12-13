import Mathlib
import Audit.A2908
import Audit.A2908s17

set_option autoImplicit false

namespace Sub.S2908s17

theorem solution : Audit.A2908.claim_17 ↔ Audit.A2908s17.claim_1 := by
  have hnot1 : ¬ Audit.A2908.claim_17 := Audit.A2908.refute_claim_17
  have hnot2 : ¬ Audit.A2908s17.claim_1 := by
    intro h
    let a : ℝ := (1 + Real.sqrt 5) / 2
    let b : ℝ := (1 - Real.sqrt 5) / 2
    let c : ℝ := Real.sqrt 5 / 2
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hab1 : a + b = 1 := by
      dsimp [a, b]
      ring
    have hab2 : a * b = -1 := by
      dsimp [a, b]
      have heq : ((1 + Real.sqrt 5) / 2) * ((1 - Real.sqrt 5) / 2) =
          (1 - Real.sqrt 5 ^ 2) / 4 := by ring
      rw [heq, hsq]
      norm_num
    have hc : (a - b) / 2 = c := by
      dsimp [a, b, c]
      ring
    have h1 := h 2 1 a b c hab1 hab2 hc rfl
    have hL : Audit.A2908s17.lucasOrd a b 2 1 = 3 := by
      unfold Audit.A2908s17.lucasOrd
      norm_num [Finset.sum_range_succ]
      linear_combination (a + b + 1) * hab1 - 2 * hab2
    rw [hL] at h1
    simp only [Audit.A2908s17.y2, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
    norm_num at h1
  constructor
  · intro h
    exact (hnot1 h).elim
  · intro h
    exact (hnot2 h).elim

end Sub.S2908s17
