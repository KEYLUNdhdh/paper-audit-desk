import Mathlib
import Audit.A3540
import Audit.A3540s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3540s4

theorem solution : Audit.A3540.claim_4 ↔ Audit.A3540s4.claim_1 := by
  constructor
  · intro _ ĉ c _
    rfl
  · intro _ w_star hw c_hat c hc
    set S : Set (Fin 1 → ℝ) := {w : Fin 1 → ℝ | (-1 / 2 : ℝ) ≤ w 0 ∧ w 0 ≤ 1 / 2}
    have hS_ne : S.Nonempty := ⟨fun _ => 0, by norm_num [S]⟩
    have h_sup : ∀ k : ℝ, Audit.A3540.supportFun S (fun _ => k) = |k| / 2 := by
      intro k
      rw [Audit.A3540.supportFun]
      apply le_antisymm
      · apply csSup_le
        · exact hS_ne.image _
        · rintro y ⟨w, hwS, rfl⟩
          simp only [dotProduct, Fin.sum_univ_one]
          have hw1 : |w 0| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hwS.1], hwS.2⟩
          calc k * w 0 ≤ |k * w 0| := le_abs_self _
            _ = |k| * |w 0| := abs_mul k (w 0)
            _ ≤ |k| * (1 / 2) := mul_le_mul_of_nonneg_left hw1 (abs_nonneg k)
            _ = |k| / 2 := by ring
      · apply le_csSup
        · refine ⟨|k| / 2, ?_⟩
          rintro y ⟨w, hwS, rfl⟩
          simp only [dotProduct, Fin.sum_univ_one]
          have hw1 : |w 0| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hwS.1], hwS.2⟩
          calc k * w 0 ≤ |k * w 0| := le_abs_self _
            _ = |k| * |w 0| := abs_mul k (w 0)
            _ ≤ |k| * (1 / 2) := mul_le_mul_of_nonneg_left hw1 (abs_nonneg k)
            _ = |k| / 2 := by ring
        · by_cases hk : 0 ≤ k
          · refine ⟨fun _ => 1 / 2, by norm_num [S], ?_⟩
            simp only [dotProduct, Fin.sum_univ_one, abs_of_nonneg hk]
            ring
          · refine ⟨fun _ => -1 / 2, by norm_num [S], ?_⟩
            simp only [dotProduct, Fin.sum_univ_one, abs_of_neg (not_le.mp hk)]
            ring
    have h_inf : Audit.A3540.optVal S (fun _ => c) = -1 / 2 := by
      rw [Audit.A3540.optVal]
      apply le_antisymm
      · apply csInf_le
        · refine ⟨-1 / 2, ?_⟩
          rintro y ⟨w, hwS, rfl⟩
          simp only [dotProduct, Fin.sum_univ_one]
          rcases hc with rfl | rfl <;> linarith [hwS.1, hwS.2]
        · refine ⟨fun _ => -c / 2, ?_, ?_⟩
          · rcases hc with rfl | rfl <;> norm_num [S]
          · simp only [dotProduct, Fin.sum_univ_one]
            rcases hc with rfl | rfl <;> norm_num
      · apply le_csInf
        · exact hS_ne.image _
        · rintro y ⟨w, hwS, rfl⟩
          simp only [dotProduct, Fin.sum_univ_one]
          rcases hc with rfl | rfl <;> linarith [hwS.1, hwS.2]
    have hw_val : w_star (fun _ => c) 0 = -c / 2 := by
      have hopt := hw (fun _ => c)
      have hmem : w_star (fun _ => c) ∈ S := hopt.1
      have hmin := hopt.2 (fun _ => -c / 2) (by rcases hc with rfl | rfl <;> norm_num [S])
      simp only [dotProduct, Fin.sum_univ_one] at hmin
      rcases hc with rfl | rfl <;> linarith [hmem.1, hmem.2]
    rw [Audit.A3540.spoPlusLoss]
    have h_sub : ((fun _ : Fin 1 => c) - (2 : ℝ) • (fun _ : Fin 1 => c_hat)) =
        fun _ => c - 2 * c_hat := by
      ext i
      simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [h_sub, h_sup, h_inf]
    simp only [dotProduct, Fin.sum_univ_one, hw_val]
    have h_abs : |c - 2 * c_hat| = |1 - 2 * c * c_hat| := by
      rcases hc with rfl | rfl
      · rw [show (-1 : ℝ) - 2 * c_hat = -(1 - 2 * (-1) * c_hat) by ring, abs_neg]
      · rw [show (1 : ℝ) - 2 * c_hat = 1 - 2 * 1 * c_hat by ring]
    rw [h_abs]
    rcases le_total 0 (1 - 2 * c * c_hat) with h | h
    · rw [abs_of_nonneg h, max_eq_right h]
      ring
    · rw [abs_of_nonpos h, max_eq_left h]
      ring

end Sub.S3540s4
