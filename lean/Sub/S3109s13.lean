import Mathlib
import Audit.A3109
import Audit.A3109s13

set_option autoImplicit false

namespace Sub.S3109s13

theorem solution : Audit.A3109.claim_13 ↔ Audit.A3109s13.claim_1 := by
  constructor
  · intro h t v r1 r2 ht
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ht
    have hh := h t v r1 r2 h1 h2 h3 h4 h5 h6 h7
    have hvnn : (0 : ℝ) ≤ v * (1 - v) := mul_nonneg h2 (by linarith)
    have hvle : v * (1 - v) ≤ 1 / 4 := by nlinarith [sq_nonneg (v - 1 / 2)]
    rcases le_total t 1 with ht1 | ht1
    · left
      have hsq : (t - 1) ^ 2 ≤ 1 := by nlinarith [h1, ht1]
      have hy0 : (0 : ℝ) ≤ v * (1 - v) / 2 * (t - 1) ^ 2 := mul_nonneg (div_nonneg hvnn (by norm_num)) (sq_nonneg _)
      have hyle : v * (1 - v) / 2 * (t - 1) ^ 2 ≤ 1 := by
        have hp : v * (1 - v) / 2 * (t - 1) ^ 2 ≤ (1 / 4 : ℝ) / 2 * 1 := mul_le_mul (by linarith) hsq (sq_nonneg _) (by norm_num)
        linarith
      have hnn1 : (0 : ℝ) ≤ 1 + r1 * (v * (1 - v) / 2 * (t - 1) ^ 2) := by nlinarith [mul_le_mul_of_nonneg_right h4 hy0, hyle]
      have hz0 : (0 : ℝ) ≤ v * (1 - v) / 2 * (1 / t - 1) ^ 2 := mul_nonneg (div_nonneg hvnn (by norm_num)) (sq_nonneg _)
      have hnn2 : (0 : ℝ) ≤ 1 + r2 * (v * (1 - v) / 2 * (1 / t - 1) ^ 2) := by nlinarith [mul_nonneg (le_of_lt h6) hz0]
      refine ⟨h1, ht1, hnn1, hnn2, ?_, ?_⟩
      · show Audit.A3109s13.exp_r r1 (v * (1 - v) / 2 * (t - 1) ^ 2) ≤ ((1 - v) + v * t) / t ^ v
        unfold Audit.A3109s13.exp_r
        rw [show v * (1 - v) / 2 * (t - 1) ^ 2 = v * (1 - v) * (t - 1) ^ 2 / 2 by ring]
        exact (hh.1 ht1).1
      · show ((1 - v) + v * t) / t ^ v ≤ Audit.A3109s13.exp_r r2 (v * (1 - v) / 2 * (1 / t - 1) ^ 2)
        unfold Audit.A3109s13.exp_r
        rw [show v * (1 - v) / 2 * (1 / t - 1) ^ 2 = v * (1 - v) * (1 / t - 1) ^ 2 / 2 by ring]
        exact (hh.1 ht1).2
    · right
      have hinv0 : (0 : ℝ) < 1 / t := by positivity
      have hinv1 : (1 : ℝ) / t ≤ 1 := (div_le_one h1).mpr ht1
      have hsq : (1 / t - 1) ^ 2 ≤ 1 := by nlinarith [hinv0, hinv1]
      have hy0 : (0 : ℝ) ≤ v * (1 - v) / 2 * (1 / t - 1) ^ 2 := mul_nonneg (div_nonneg hvnn (by norm_num)) (sq_nonneg _)
      have hyle : v * (1 - v) / 2 * (1 / t - 1) ^ 2 ≤ 1 := by
        have hp : v * (1 - v) / 2 * (1 / t - 1) ^ 2 ≤ (1 / 4 : ℝ) / 2 * 1 := mul_le_mul (by linarith) hsq (sq_nonneg _) (by norm_num)
        linarith
      have hnn1 : (0 : ℝ) ≤ 1 + r1 * (v * (1 - v) / 2 * (1 / t - 1) ^ 2) := by nlinarith [mul_le_mul_of_nonneg_right h4 hy0, hyle]
      have hz0 : (0 : ℝ) ≤ v * (1 - v) / 2 * (t - 1) ^ 2 := mul_nonneg (div_nonneg hvnn (by norm_num)) (sq_nonneg _)
      have hnn2 : (0 : ℝ) ≤ 1 + r2 * (v * (1 - v) / 2 * (t - 1) ^ 2) := by nlinarith [mul_nonneg (le_of_lt h6) hz0]
      refine ⟨ht1, hnn1, hnn2, ?_, ?_⟩
      · show Audit.A3109s13.exp_r r1 (v * (1 - v) / 2 * (1 / t - 1) ^ 2) ≤ ((1 - v) + v * t) / t ^ v
        unfold Audit.A3109s13.exp_r
        rw [show v * (1 - v) / 2 * (1 / t - 1) ^ 2 = v * (1 - v) * (1 / t - 1) ^ 2 / 2 by ring]
        exact (hh.2 ht1).1
      · show ((1 - v) + v * t) / t ^ v ≤ Audit.A3109s13.exp_r r2 (v * (1 - v) / 2 * (t - 1) ^ 2)
        unfold Audit.A3109s13.exp_r
        rw [show v * (1 - v) / 2 * (t - 1) ^ 2 = v * (1 - v) * (t - 1) ^ 2 / 2 by ring]
        exact (hh.2 ht1).2
  · intro h t v r1 r2 h1 h2 h3 h4 h5 h6 h7
    have hh := h t v r1 r2 ⟨h1, h2, h3, h4, h5, h6, h7⟩
    constructor
    · intro ht1
      rcases hh with ⟨-, -, -, -, ha, hb⟩ | ⟨ha1, -, -, hb1, hb2⟩
      · constructor
        · unfold Audit.A3109s13.exp_r at ha
          rwa [show v * (1 - v) * (t - 1) ^ 2 / 2 = v * (1 - v) / 2 * (t - 1) ^ 2 by ring]
        · unfold Audit.A3109s13.exp_r at hb
          rwa [show v * (1 - v) * (1 / t - 1) ^ 2 / 2 = v * (1 - v) / 2 * (1 / t - 1) ^ 2 by ring]
      · have ht_eq : t = 1 := le_antisymm ht1 ha1
        subst ht_eq
        constructor <;> simp [Audit.A3109s13.exp_r]
    · intro ht1
      rcases hh with ⟨-, ha1, -, -, ha, hb⟩ | ⟨-, -, -, ha, hb⟩
      · have ht_eq : t = 1 := le_antisymm ha1 ht1
        subst ht_eq
        constructor <;> simp [Audit.A3109s13.exp_r]
      · constructor
        · unfold Audit.A3109s13.exp_r at ha
          rwa [show v * (1 - v) * (1 / t - 1) ^ 2 / 2 = v * (1 - v) / 2 * (1 / t - 1) ^ 2 by ring]
        · unfold Audit.A3109s13.exp_r at hb
          rwa [show v * (1 - v) * (t - 1) ^ 2 / 2 = v * (1 - v) / 2 * (t - 1) ^ 2 by ring]

end Sub.S3109s13
