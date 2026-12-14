import Mathlib
import Audit.A3308
import Audit.A3308s6

set_option autoImplicit false

namespace Sub.S3308s6

theorem solution : Audit.A3308.claim_6 ↔ Audit.A3308s6.claim_1 := by
  apply iff_of_false
  · intro h
    have h1 := h 1 1 (fun _ _ => (1 : ℝ)) (fun _ _ => one_pos) 1 2 one_pos (by norm_num)
    have key := (h1.1 0).1
    simp only [Audit.A3308.rowMass, Fin.sum_univ_one, Audit.A3308.bh, div_one] at key
    have e1 : (1 : ℝ) < Real.exp 1 := by
      have h2 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have e12 : Real.exp 1 < Real.exp 2 := Real.exp_strictMono (by norm_num)
    have hlt := one_div_lt_one_div_of_lt (by linarith : (0 : ℝ) < Real.exp 1 - 1)
      (by linarith : Real.exp 1 - 1 < Real.exp 2 - 1)
    linarith
  · intro h
    have h1 := h 1 1 one_pos one_pos 2 1 (by norm_num) one_pos
      (fun _ _ => (1 : ℝ)) (fun _ _ => one_pos) (fun u => 1 / (Real.exp u - 1)) rfl
    have key := h1.1
    simp only [Fin.sum_univ_one, div_one] at key
    have e1 : (1 : ℝ) < Real.exp 1 := by
      have h2 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have e12 : Real.exp 1 < Real.exp 2 := Real.exp_strictMono (by norm_num)
    have hlt := one_div_lt_one_div_of_lt (by linarith : (0 : ℝ) < Real.exp 1 - 1)
      (by linarith : Real.exp 1 - 1 < Real.exp 2 - 1)
    linarith

end Sub.S3308s6
