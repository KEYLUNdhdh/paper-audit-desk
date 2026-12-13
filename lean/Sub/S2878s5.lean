import Mathlib
import Audit.A2878
import Audit.A2878s5

set_option autoImplicit false

namespace Sub.S2878s5

theorem solution : Audit.A2878.claim_5 ↔ Audit.A2878s5.claim_1 := by
  have h5 : ¬ Audit.A2878.claim_5 := Audit.A2878.refute_claim_5
  have h1 : ¬ Audit.A2878s5.claim_1 := by
    intro h
    have hec : Audit.A2878s5.edgeCount (fun v : Fin 4 => if v = 3 then (1 : ℕ) else 0) = 3 := by
      decide
    have htur : Audit.A2878s5.edgeCount (Audit.A2878s5.turanPartition 4 2) = 4 := by
      decide
    have hed : Audit.A2878s5.editDistance (fun v : Fin 4 => if v = 3 then (1 : ℕ) else 0)
        (Audit.A2878s5.turanPartition 4 2) = 3 := by
      decide
    have hc : ∀ x : Fin 4, (if x = 3 then (1 : ℕ) else 0) < 2 := by
      decide
    have hge : (Audit.A2878s5.edgeCount (fun v : Fin 4 => if v = 3 then (1 : ℕ) else 0) : ℝ)
        ≥ (Audit.A2878s5.edgeCount (Audit.A2878s5.turanPartition 4 2) : ℝ) - 2 * 1 := by
      rw [hec, htur]
      norm_num
    have hle := h 4 2 1 (by norm_num) (by norm_num) (by norm_num)
      (fun v : Fin 4 => if v = 3 then (1 : ℕ) else 0) hc hge
    rw [hed] at hle
    have hsqrt : Real.sqrt ((1 : ℝ) / (2 : ℝ)) < 3 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hmul := mul_lt_mul_of_pos_left hsqrt (show (0 : ℝ) < 4 by norm_num)
    push_cast at hle
    linarith
  constructor
  · intro h
    exact (h5 h).elim
  · intro h
    exact (h1 h).elim

end Sub.S2878s5
