import Mathlib
import Audit.A3608
import Audit.A3608s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3608s2

theorem solution : Audit.A3608.claim_2 ↔ Audit.A3608s2.claim_1 := by
  have keyMin : ∀ a b : ℝ, 0 < a → 0 < b →
      (1 / a) * (1 + Real.log a) ≤ (1 / b) * (1 + (b / a) * Real.log b) := by
    intro a b ha hb
    have h0 : (0 : ℝ) < b / a := div_pos hb ha
    have h1 : 1 - a / b ≤ Real.log b - Real.log a := by
      have h := Real.one_sub_inv_le_log_of_pos h0
      rwa [inv_div, Real.log_div (ne_of_gt hb) (ne_of_gt ha)] at h
    have h2 : (1 / b) * (1 + (b / a) * Real.log b) = (a / b + Real.log b) / a := by
      field_simp [ha.ne', hb.ne'] <;> ring
    have h3 : (1 / a) * (1 + Real.log a) = (1 + Real.log a) / a := by ring
    rw [h2, h3]
    apply div_le_div_of_nonneg_right _ (le_of_lt ha)
    linarith
  have keyMono : ∀ a x y : ℝ, 0 < y → y ≤ x → x ≤ a →
      (1 / x) * (1 + (x / a) * Real.log x) ≤ (1 / y) * (1 + (y / a) * Real.log y) := by
    intro a x y hy hyx hxa
    have hx : 0 < x := lt_of_lt_of_le hy hyx
    have ha : 0 < a := lt_of_lt_of_le hx hxa
    have hxy : (0 : ℝ) < x / y := div_pos hx hy
    have hx1 : 1 ≤ x / y := (one_le_div hy).mpr hyx
    have hlognn : 0 ≤ Real.log (x / y) := Real.log_nonneg hx1
    have hloga : Real.log (x / y) / a ≤ Real.log (x / y) / x := by gcongr
    have hlogle : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos hxy
    have hlogb : Real.log (x / y) / x ≤ (x / y - 1) / x :=
      div_le_div_of_nonneg_right hlogle (le_of_lt hx)
    have e1 : (1 / x) * (1 + (x / a) * Real.log x) = 1 / x + Real.log x / a := by
      field_simp [hx.ne', ha.ne'] <;> ring
    have e2 : (1 / y) * (1 + (y / a) * Real.log y) = 1 / y + Real.log y / a := by
      field_simp [hy.ne', ha.ne'] <;> ring
    have e3 : Real.log (x / y) / a = Real.log x / a - Real.log y / a := by
      rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy)]
      ring
    have e4 : (x / y - 1) / x = 1 / y - 1 / x := by
      field_simp [hx.ne', hy.ne'] <;> ring
    rw [e1, e2]
    linarith
  have left : Audit.A3608.claim_2 := by
    constructor
    · intro n mu k hn hmu hk hkn
      have hnR : (0 : ℝ) < (n : ℝ) := by
        have h : 0 < n := by omega
        exact_mod_cast h
      have hle : (n : ℝ) ≤ (n : ℝ) * mu := by
        have h := mul_le_mul_of_nonneg_left hmu (le_of_lt hnR)
        simpa using h
      unfold Audit.A3608.repAvg
      exact keyMono ((n : ℝ) * mu) (n : ℝ) k hk hkn hle
    · intro n v k hv hn hk hkn
      have hnR : (0 : ℝ) < (n : ℝ) := by
        have h : 0 < n := by omega
        exact_mod_cast h
      have hvR : (0 : ℝ) < (v : ℝ) := by
        have h : 0 < v := by omega
        exact_mod_cast h
      have hmu : (0 : ℝ) < 1 / (v : ℝ) := by positivity
      have ha : (0 : ℝ) < (n : ℝ) * (1 / (v : ℝ)) := mul_pos hnR hmu
      have harg : (1 / (v : ℝ)) * (n : ℝ) = (n : ℝ) * (1 / (v : ℝ)) := by ring
      have e1 : Audit.A3608.repAvg n (1 / (v : ℝ)) ((1 / (v : ℝ)) * (n : ℝ))
          = (1 / ((n : ℝ) * (1 / (v : ℝ)))) * (1 + Real.log ((n : ℝ) * (1 / (v : ℝ)))) := by
        unfold Audit.A3608.repAvg
        rw [harg]
        field_simp [ha.ne', hnR.ne', hvR.ne'] <;> ring
      constructor
      · rw [e1]
        unfold Audit.A3608.repAvg
        exact keyMin ((n : ℝ) * (1 / (v : ℝ))) k ha hk
      · rw [e1]
  have right : Audit.A3608s2.claim_1 := by
    intro n μ hn hμ
    dsimp only
    constructor
    · intro hμ1 k hk1 hkn
      have hk : (0 : ℝ) < k := by linarith
      have hle : n ≤ n * μ := by
        have h := mul_le_mul_of_nonneg_left hμ1 (le_of_lt hn)
        simpa using h
      exact keyMono (n * μ) n k hk hkn hle
    · intro hv
      obtain ⟨v, hv1, hμv⟩ := hv
      have ha : (0 : ℝ) < n * μ := mul_pos hn hμ
      have harg : μ * n = n * μ := by ring
      have e1 : (1 / (μ * n)) * (1 + (μ * n / (n * μ)) * Real.log (μ * n))
          = (1 / (n * μ)) * (1 + Real.log (n * μ)) := by
        rw [harg]
        field_simp [ha.ne', hn.ne', hμ.ne'] <;> ring
      constructor
      · intro k hk1 hkn
        have hk : (0 : ℝ) < k := by linarith
        rw [e1]
        exact keyMin (n * μ) k ha hk
      · rw [e1]
  exact iff_of_true left right

end Sub.S3608s2
