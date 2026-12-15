import Mathlib
import Audit.A2708
import Audit.A2708s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2708s20

theorem solution : Audit.A2708.claim_20 ↔ Audit.A2708s20.claim_1 := by
  have h20 : Audit.A2708.claim_20 := by
    intro ℓ hℓ a ha
    have hℓ1 : 1 ≤ ℓ := by omega
    have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
    have hℓne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓpos
    have hdvd : 2 ∣ ℓ * (ℓ - 1) := by
      have hev : Even ((ℓ - 1) * ((ℓ - 1) + 1)) := Nat.even_mul_succ_self (ℓ - 1)
      have hsucc : (ℓ - 1) + 1 = ℓ := by omega
      rw [hsucc, Nat.mul_comm] at hev
      exact even_iff_two_dvd.mp hev
    have hchooseR : (ℓ.choose 2 : ℝ) = (ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right ℓ, Nat.cast_div hdvd (by norm_num : (2 : ℝ) ≠ 0)]
      push_cast [Nat.cast_sub hℓ1]
      ring
    have haℓpos : (0 : ℝ) < a ^ ℓ := pow_pos ha ℓ
    have hpow : a ^ (ℓ - 1) * a = a ^ ℓ := by
      conv_rhs => rw [← Nat.sub_add_cancel hℓ1]
      rw [pow_succ]
    have hstep : (ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 * a ^ (ℓ - 1) * (a / (ℓ : ℝ) ^ 2)
        = (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (a ^ ℓ / 2) := by
      have e1 : (ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 * a ^ (ℓ - 1) * (a / (ℓ : ℝ) ^ 2)
          = ((ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 / (ℓ : ℝ) ^ 2) * (a ^ (ℓ - 1) * a) := by ring
      rw [e1, hpow]
      field_simp <;> ring
    have hfac : ((ℓ : ℝ) - 1) / (ℓ : ℝ) < 1 := by
      rw [div_lt_one hℓpos]
      linarith
    rw [hchooseR, hstep]
    have hlt := mul_lt_mul_of_pos_right hfac (show (0 : ℝ) < a ^ ℓ / 2 by linarith)
    simpa using hlt
  have h1 : Audit.A2708s20.claim_1 := by
    intro n k ℓ Δ α αt μ hℓ hαpos hαle1 hααt hαtle1 hk1 hkbound hΔ hμ
    have hℓ1 : 1 ≤ ℓ := by omega
    have hTpos : (0 : ℝ) < αt := lt_of_lt_of_le hαpos hααt
    have hkposR : (0 : ℝ) < (k : ℝ) := by
      have hk0 : 0 < k := by omega
      exact_mod_cast hk0
    have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkposR
    have hαne : α ≠ 0 := ne_of_gt hαpos
    have hpowαne : α ^ (ℓ - 1) ≠ 0 := pow_ne_zero (ℓ - 1) hαne
    have hpowαpos : (0 : ℝ) < α ^ (ℓ - 1) := pow_pos hαpos (ℓ - 1)
    have hΔge : 4 / α ^ (ℓ - 1) * (n : ℝ) / (k : ℝ) ≤ (Δ : ℝ) := by
      rw [hΔ]
      exact Nat.le_ceil _
    have hμge : (4 / α ^ (ℓ - 1) * (n : ℝ) / (k : ℝ)) * αt ^ ℓ / 2 ≤ μ := by
      have hmul := mul_le_mul_of_nonneg_right hΔge (pow_nonneg hTpos.le ℓ)
      rw [hμ]
      linarith
    have hpowle : α ^ (ℓ - 1) ≤ αt ^ (ℓ - 1) := pow_le_pow_left₀ hαpos.le hααt (ℓ - 1)
    have hratio : (1 : ℝ) ≤ αt ^ (ℓ - 1) / α ^ (ℓ - 1) := (one_le_div hpowαpos).mpr hpowle
    have hpowT : αt ^ (ℓ - 1) * αt = αt ^ ℓ := by
      conv_rhs => rw [← Nat.sub_add_cancel hℓ1]
      rw [pow_succ]
    have heq : (4 / α ^ (ℓ - 1) * (n : ℝ) / (k : ℝ)) * αt ^ ℓ / 2
        = (2 * αt * (n : ℝ) / (k : ℝ)) * (αt ^ (ℓ - 1) / α ^ (ℓ - 1)) := by
      rw [← hpowT]
      field_simp [hkne, hpowαne] <;> ring
    have hDnn : (0 : ℝ) ≤ 2 * αt * (n : ℝ) / (k : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hTpos.le) (Nat.cast_nonneg n)) hkposR.le
    have hDle : 2 * αt * (n : ℝ) / (k : ℝ)
        ≤ (2 * αt * (n : ℝ) / (k : ℝ)) * (αt ^ (ℓ - 1) / α ^ (ℓ - 1)) :=
      le_mul_of_one_le_right hDnn hratio
    rw [heq] at hμge
    exact le_trans hDle hμge
  constructor
  · intro _
    exact h1
  · intro _
    exact h20

end Sub.S2708s20
