import Mathlib
import Audit.A2686
import Audit.A2686s15

set_option autoImplicit false

namespace Sub.S2686s15

theorem solution : Audit.A2686.claim_15 ↔ Audit.A2686s15.claim_1 := by
  have h15 : Audit.A2686.claim_15 := by
    intro q n hq hn
    have hq0 : q ≠ 0 := ne_of_gt hq
    have hexp : Real.exp (-((1 / (256 * q)) * (1024 * q * Real.log q))) = (q ^ 4)⁻¹ := by
      have h1 : (1 / (256 * q)) * (1024 * q * Real.log q) = 4 * Real.log q := by
        field_simp
        ring
      rw [h1, Real.exp_neg]
      congr 1
      have h2 : (4 : ℝ) * Real.log q = ((4 : ℕ) : ℝ) * Real.log q := by
        push_cast
        ring
      rw [h2, Real.exp_nat_mul, Real.exp_log hq]
    rw [hexp]
  have h1claim : Audit.A2686s15.claim_1 := by
    intro q hpp hbig
    dsimp only
    have hqnat : 0 < q := by
      have hpos : 0 < 2 ^ 40 := by positivity
      omega
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqnat
    have hqR1 : (1 : ℝ) ≤ (q : ℝ) := by
      have h1q : 1 ≤ q := by
        have hpos : 0 < 2 ^ 40 := by positivity
        omega
      exact_mod_cast h1q
    have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqR
    have hexp1 : Real.exp (-(1 / (256 * (q : ℝ))) * (1024 * (q : ℝ) * Real.log (q : ℝ))) = ((q : ℝ) ^ 4)⁻¹ := by
      have h1 : -(1 / (256 * (q : ℝ))) * (1024 * (q : ℝ) * Real.log (q : ℝ)) = -(4 * Real.log (q : ℝ)) := by
        field_simp
        ring
      rw [h1, Real.exp_neg]
      congr 1
      have h2 : (4 : ℝ) * Real.log (q : ℝ) = ((4 : ℕ) : ℝ) * Real.log (q : ℝ) := by
        push_cast
        ring
      rw [h2, Real.exp_nat_mul, Real.exp_log hqR]
    have hexp2 : Real.exp (-4 * Real.log (q : ℝ)) = ((q : ℝ) ^ 4)⁻¹ := by
      have h1 : -4 * Real.log (q : ℝ) = -(4 * Real.log (q : ℝ)) := by ring
      rw [h1, Real.exp_neg]
      congr 1
      have h2 : (4 : ℝ) * Real.log (q : ℝ) = ((4 : ℕ) : ℝ) * Real.log (q : ℝ) := by
        push_cast
        ring
      rw [h2, Real.exp_nat_mul, Real.exp_log hqR]
    refine ⟨?_, ?_, ?_⟩
    · rw [hexp1, hexp2]
    · rw [hexp2]
    · have hnn : (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 - (q : ℝ) + 1) ≤ (q : ℝ) ^ 4 := by
        have hnn1 : 0 ≤ (q : ℝ) ^ 2 * ((q : ℝ) - 1) := by
          apply mul_nonneg
          · positivity
          · linarith
        nlinarith [hnn1]
      have hq4pos : (0 : ℝ) < (q : ℝ) ^ 4 := by positivity
      have hle1 : ((q : ℝ) ^ 4)⁻¹ * ((q : ℝ) ^ 2 * ((q : ℝ) ^ 2 - (q : ℝ) + 1)) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left hnn (inv_nonneg.mpr (le_of_lt hq4pos))
        rwa [inv_mul_cancel₀ (ne_of_gt hq4pos)] at hmul
      have hle2 : (1 : ℝ) ≤ 2 ^ 24 * (q : ℝ) ^ 2 := by
        have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hqR1) (show (0 : ℝ) ≤ (q : ℝ) + 1 by linarith)]
        have h24 : (1 : ℝ) ≤ (2 : ℝ) ^ 24 := by norm_num
        nlinarith [mul_nonneg (sub_nonneg.mpr h24) (show (0 : ℝ) ≤ (q : ℝ) ^ 2 by positivity), hq2]
      exact le_trans hle1 hle2
  exact ⟨fun _ => h1claim, fun _ => h15⟩

end Sub.S2686s15
