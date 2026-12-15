import Mathlib
import Audit.A3832
import Audit.A3832s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3832s2

theorem solution : Audit.A3832.claim_2 ↔ Audit.A3832s2.claim_1 := by
  have hexp1 : Real.exp 1 < 2.8 := by
    linarith [Real.exp_one_lt_d9]
  have hexp5 : Real.exp 5 ≤ 1000 := by
    have hle : Real.exp 1 ^ 5 ≤ (2.8 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Real.exp_nonneg 1) hexp1.le 5
    have heq : Real.exp 5 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [heq]
    linarith
  have hlog : (5 : ℝ) ≤ Real.log 1000 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr hexp5
  have hlog' : Real.log (1 / 1000 : ℝ) ≤ -5 := by
    have heq : Real.log (1 / 1000 : ℝ) = -Real.log 1000 := by
      rw [one_div, Real.log_inv]
    rw [heq]
    linarith
  have hnot2 : ¬ Audit.A3832.claim_2 := by
    intro h
    have hu : (1 / 1001 : ℝ) / (1 - 1 / 1001) = 1 / 1000 := by norm_num
    have hG : ∀ m : ℕ, m ≤ 6 → Audit.A3832.G_u (1 / 1000 : ℝ) m = 1 / 1000 := by
      intro m hm
      unfold Audit.A3832.G_u
      rw [if_pos]
      have hmcast : (m : ℝ) ≤ 6 := by exact_mod_cast hm
      linarith
    have hG2 : Audit.A3832.G_u (1 / 1000 : ℝ) 2 = 1 / 1000 := hG 2 (by norm_num)
    have hG4 : Audit.A3832.G_u (1 / 1000 : ℝ) 4 = 1 / 1000 := hG 4 (by norm_num)
    have hG6 : Audit.A3832.G_u (1 / 1000 : ℝ) 6 = 1 / 1000 := hG 6 (by norm_num)
    specialize h 1000 1 2 1 (1 / 1001 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hf0 : Audit.A3832.f_conv 1000 1 2 (1 / 1001 : ℝ) 0 = 1 := by
      unfold Audit.A3832.f_conv
      rw [hu, hG2, hG6]
      norm_num
    have hf1 : Audit.A3832.f_conv 1000 1 2 (1 / 1001 : ℝ) 1 = 3 := by
      unfold Audit.A3832.f_conv
      rw [hu, hG2, hG4]
      norm_num [Finset.prod_range_succ]
    have hf2 : Audit.A3832.f_conv 1000 1 2 (1 / 1001 : ℝ) 2 = 3 := by
      unfold Audit.A3832.f_conv
      rw [hu, hG2]
      norm_num [Finset.prod_range_succ]
    rw [show (1 + 1 : ℕ) = 2 from rfl, show (1 - 1 : ℕ) = 0 from rfl, hf0, hf1, hf2] at h
    norm_num at h
  have hnot1 : ¬ Audit.A3832s2.claim_1 := by
    intro h
    have hnn : ∀ m : ℕ, 0 ≤ (fun m => if m = 4 then (10 : ℝ) else if m = 2 then 1 else 0) m := by
      intro m
      dsimp only
      split_ifs <;> norm_num
    have hge : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        (1 : ℝ) ^ k * (1 : ℝ) ^ (2 * 2 - k) *
          (Finset.Ico 0 k).prod (fun j => (2 * 2 - 2 * j - 1 : ℝ)) *
          ((fun m => if m = 4 then (10 : ℝ) else if m = 2 then 1 else 0) 2) ^ (k - 1 : ℤ) *
          (fun m => if m = 4 then (10 : ℝ) else if m = 2 then 1 else 0) (2 * 2 - 2 * k + 2) < 0 ∨
        0 ≤ (1 : ℝ) ^ k * (1 : ℝ) ^ (2 * 2 - k) *
          (Finset.Ico 0 k).prod (fun j => (2 * 2 - 2 * j - 1 : ℝ)) *
          ((fun m => if m = 4 then (10 : ℝ) else if m = 2 then 1 else 0) 2) ^ (k - 1 : ℤ) *
          (fun m => if m = 4 then (10 : ℝ) else if m = 2 then 1 else 0) (2 * 2 - 2 * k + 2) := by
      intro k hk1 hk2
      interval_cases k <;> refine Or.inr ?_ <;> norm_num [← Finset.range_eq_Ico, Finset.prod_range_succ]
    specialize h 1 1 2 (fun m => if m = 4 then (10 : ℝ) else if m = 2 then 1 else 0)
      (by norm_num) (by norm_num) (by norm_num) hnn hge 1 (by norm_num) (by norm_num)
    dsimp only at h
    norm_num [← Finset.range_eq_Ico, Finset.prod_range_succ] at h
  exact iff_of_false hnot2 hnot1

end Sub.S3832s2
