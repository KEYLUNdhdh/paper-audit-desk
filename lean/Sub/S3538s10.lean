import Mathlib
import Audit.A3538
import Audit.A3538s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3538s10

theorem solution : Audit.A3538.claim_10 ↔ Audit.A3538s10.claim_1 := by
  constructor
  · intro _ x hx
    have hx1 : (0:ℝ) < x + 1 := by linarith
    have h1 : (1:ℝ) < (10:ℝ) ^ (x + 1) := Real.one_lt_rpow (by norm_num) hx1
    have hpos : (0:ℝ) < (10:ℝ) ^ (x + 1) - 1 := by linarith
    have hlt : (10:ℝ) ^ (x + 1) - 1 < (10:ℝ) ^ (x + 1) := sub_lt_self _ zero_lt_one
    have hlog := Real.log_lt_log hpos hlt
    have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hrewrite : Real.log ((10:ℝ) ^ (x + 1)) = (x + 1) * Real.log 10 :=
      Real.log_rpow (by norm_num) _
    rw [hrewrite] at hlog
    have hdiv : Real.log ((10:ℝ) ^ (x + 1) - 1) / Real.log 2 <
        ((x + 1) * Real.log 10) / Real.log 2 := by
      have h2 : (0:ℝ) < (Real.log 2)⁻¹ := inv_pos.mpr hlog2
      have hmul := mul_lt_mul_of_pos_right hlog h2
      simpa only [div_eq_mul_inv] using hmul
    exact hdiv
  · intro _
    have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h1000 : Real.log 1000 = 3 * Real.log 10 := by
      have h : (1000:ℝ) = (10:ℝ) ^ 3 := by norm_num
      rw [h, Real.log_pow]
      push_cast
      ring
    have h1024 : Real.log 1024 = 10 * Real.log 2 := by
      have h : (1024:ℝ) = (2:ℝ) ^ 10 := by norm_num
      rw [h, Real.log_pow]
      push_cast
      ring
    have hcmp : Real.log 1000 < Real.log 1024 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h3 : 3 * Real.log 10 < 10 * Real.log 2 := by linarith
    have hc : Real.logb 2 10 < 10 / 3 := by
      have h : Real.logb 2 10 = Real.log 10 / Real.log 2 := rfl
      rw [h]
      have h2 : (0:ℝ) < (Real.log 2)⁻¹ := inv_pos.mpr hlog2
      have h4 : Real.log 10 < (10 / 3) * Real.log 2 := by linarith
      have hmul := mul_lt_mul_of_pos_right h4 h2
      calc Real.log 10 / Real.log 2
          = Real.log 10 * (Real.log 2)⁻¹ := by rw [div_eq_mul_inv]
        _ < ((10 / 3) * Real.log 2) * (Real.log 2)⁻¹ := hmul
        _ = 10 / 3 := by field_simp
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hexp : (((2 + k : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_natCast, pow_succ']
    have hcast2 : ((2 + k : ℕ) : ℝ) + 1 = (k : ℝ) + 3 := by
      push_cast
      ring
    rw [hcast2]
    have hkey : ∀ k : ℕ, ((k : ℝ) + 3) * (10 / 3) ≤ 10 * (10 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
          push_cast
          ring
        rw [hcast, pow_succ']
        have hge : (1 : ℝ) ≤ (10 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith [ih, hge, pow_nonneg (by norm_num : (0:ℝ) ≤ 10) k]
    have hk := hkey k
    have hpos : (0:ℝ) < (k : ℝ) + 3 := by
      have hnn : (0:ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hstep : ((k : ℝ) + 3) * Real.logb 2 10 < ((k : ℝ) + 3) * (10 / 3) :=
      mul_lt_mul_of_pos_left hc hpos
    linarith

end Sub.S3538s10
