import Mathlib
import Audit.A2686
import Audit.A2686s18

set_option autoImplicit false

namespace Sub.S2686s18

theorem solution : Audit.A2686.claim_18 ↔ Audit.A2686s18.claim_1 := by
  have hlog2half : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  constructor
  · intro _
    intro q hqprime hqge
    have hqposN : 0 < q := lt_of_lt_of_le (by norm_num) hqge
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqposN
    have hqgeR : (2 : ℝ) ^ 40 ≤ (q : ℝ) := by exact_mod_cast hqge
    have hq1 : (1 : ℝ) < (q : ℝ) := by
      have h12 : (1 : ℝ) < (2 : ℝ) ^ 40 := by norm_num
      linarith
    have hlogpos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
    have hA : 0 ≤ (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := mul_nonneg hqpos.le (sq_nonneg _)
    show (q : ℝ) ^ (4 * (1024 * (q : ℝ) * Real.log (q : ℝ))) ≤ Real.exp ((2 ^ 30 * (q : ℝ) * (Real.log (q : ℝ)) ^ 2) / 2) ∧ Real.exp ((2 ^ 30 * (q : ℝ) * (Real.log (q : ℝ)) ^ 2) / 2) ≤ (2 : ℝ) ^ (2 ^ 30 * (q : ℝ) * (Real.log (q : ℝ)) ^ 2)
    constructor
    · rw [Real.rpow_def_of_pos hqpos]
      apply Real.exp_le_exp.mpr
      have e1 : Real.log (q : ℝ) * (4 * (1024 * (q : ℝ) * Real.log (q : ℝ))) = 4096 * ((q : ℝ) * (Real.log (q : ℝ)) ^ 2) := by ring
      have e2 : (2 ^ 30 * (q : ℝ) * (Real.log (q : ℝ)) ^ 2) / 2 = (2 : ℝ) ^ 29 * ((q : ℝ) * (Real.log (q : ℝ)) ^ 2) := by ring
      rw [e1, e2]
      nlinarith [hA]
    · rw [Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num)]
      apply Real.exp_le_exp.mpr
      have hT : 0 ≤ 2 ^ 30 * (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := by positivity
      have hle := mul_le_mul_of_nonneg_right hlog2half hT
      have heq : (2 ^ 30 * (q : ℝ) * (Real.log (q : ℝ)) ^ 2) / 2 = (1 / 2) * (2 ^ 30 * (q : ℝ) * (Real.log (q : ℝ)) ^ 2) := by ring
      rw [heq]
      exact hle
  · intro _
    intro q hq
    have hlogpos : 0 < Real.log q := Real.log_pos hq
    have hA : 0 ≤ q * (Real.log q) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    constructor
    · rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < q)]
      apply Real.exp_le_exp.mpr
      have e1 : Real.log q * ((1024 * q * Real.log q) * 4) = 4096 * (q * (Real.log q) ^ 2) := by ring
      have e2 : (2 : ℝ) ^ 29 * q * (Real.log q) ^ 2 = (2 : ℝ) ^ 29 * (q * (Real.log q) ^ 2) := by ring
      rw [e1, e2]
      nlinarith [hA]
    · rw [Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num)]
      apply Real.exp_le_exp.mpr
      have hT : 0 ≤ 2 ^ 30 * q * (Real.log q) ^ 2 := by positivity
      have hle := mul_le_mul_of_nonneg_right hlog2half hT
      have heq : (2 : ℝ) ^ 29 * q * (Real.log q) ^ 2 = (1 / 2) * (2 ^ 30 * q * (Real.log q) ^ 2) := by ring
      rw [heq]
      exact hle

end Sub.S2686s18
