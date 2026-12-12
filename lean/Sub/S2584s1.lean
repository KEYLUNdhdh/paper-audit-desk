import Mathlib
import Audit.A2584
import Audit.A2584s1

set_option autoImplicit false

namespace Sub.S2584s1

theorem solution : Audit.A2584.claim_1 ↔ Audit.A2584s1.claim_1 := by
  apply iff_of_false
  · exact Audit.A2584.refute_claim_1
  · intro hb
    have hgen : Audit.A2584s1.GeneralPseudoHomogeneous Audit.A2584.tHalf Audit.A2584.fHalf := by
      have hg := Audit.A2584.tHalf_gen
      unfold Audit.A2584.GenPseudoHomog Audit.A2584.IsTNorm at hg
      unfold Audit.A2584s1.GeneralPseudoHomogeneous Audit.A2584s1.IsTNorm Audit.A2584s1.IsBinaryFunction01 Audit.A2584s1.In01
      simp only [Set.mem_Icc] at hg
      exact hg
    unfold Audit.A2584s1.claim_1 at hb
    have hdisj := (hb Audit.A2584.tHalf Audit.A2584.fHalf).mp hgen
    have h14 : Audit.A2584s1.In01 (1/4 : ℝ) := ⟨by norm_num, by norm_num⟩
    have h34 : Audit.A2584s1.In01 (3/4 : ℝ) := ⟨by norm_num, by norm_num⟩
    have h12 : Audit.A2584s1.In01 (1/2 : ℝ) := ⟨by norm_num, by norm_num⟩
    rcases hdisj with hb | hb | hb | hb | hb | hb
    · unfold Audit.A2584s1.Case1 at hb
      have hcontra := hb.1 (1/4) (1/4) h14 h14
      rw [Audit.A2584.tHalf_diag_zero (by norm_num) (by norm_num) (by norm_num), min_self] at hcontra
      norm_num at hcontra
    · unfold Audit.A2584s1.Case2 at hb
      obtain ⟨β, hβ, hTp, -⟩ := hb
      have hβne : β ≠ 0 := ne_of_gt hβ
      have hpos := (hTp (3/4) (3/4) h34 h34).1 ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      rw [Audit.A2584.tHalf_diag_self (by norm_num) (by norm_num) (by norm_num)] at hpos
      have hu2 : (3/4 : ℝ) ^ β + (3/4 : ℝ) ^ β - 1 = 2 * (3/4 : ℝ) ^ β - 1 := by ring
      rw [hu2] at hpos
      simp only [one_div] at hpos
      have hupos : (0 : ℝ) < (3/4 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) β
      have hult1 : (3/4 : ℝ) ^ β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
      by_cases h2u : 2 * (3/4 : ℝ) ^ β - 1 ≤ 0
      · rw [max_eq_right h2u, Real.zero_rpow (inv_ne_zero hβne)] at hpos
        norm_num at hpos
      · have h2upos : (0 : ℝ) < 2 * (3/4 : ℝ) ^ β - 1 := lt_of_not_ge h2u
        rw [max_eq_left h2upos.le] at hpos
        have hraise := congrArg (fun z : ℝ => z ^ β) hpos
        rw [← Real.rpow_mul h2upos.le, inv_mul_cancel₀ hβne, Real.rpow_one] at hraise
        linarith
    · unfold Audit.A2584s1.Case3 at hb
      have hcontra := hb.1 (1/4) (1/4) h14 h14
      rw [Audit.A2584.tHalf_diag_zero (by norm_num) (by norm_num) (by norm_num)] at hcontra
      norm_num at hcontra
    · unfold Audit.A2584s1.Case4 at hb
      obtain ⟨β, hβ, hTp, -⟩ := hb
      have hβne : β ≠ 0 := ne_of_lt hβ
      have hpos := (hTp (3/4) (3/4) h34 h34).1 ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      rw [Audit.A2584.tHalf_diag_self (by norm_num) (by norm_num) (by norm_num)] at hpos
      have hu2 : (3/4 : ℝ) ^ β + (3/4 : ℝ) ^ β - 1 = 2 * (3/4 : ℝ) ^ β - 1 := by ring
      rw [hu2] at hpos
      simp only [one_div] at hpos
      have hu1lt : (1 : ℝ) < (3/4 : ℝ) ^ β := by
        have h1 : ((3/4 : ℝ)⁻¹) ^ (-β) = (3/4 : ℝ) ^ β := by
          rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3/4), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3/4), inv_inv]
        rw [← h1]
        exact Real.one_lt_rpow (by norm_num) (by linarith)
      have h2upos : (0 : ℝ) < 2 * (3/4 : ℝ) ^ β - 1 := by linarith
      have hraise := congrArg (fun z : ℝ => z ^ β) hpos
      rw [← Real.rpow_mul h2upos.le, inv_mul_cancel₀ hβne, Real.rpow_one] at hraise
      linarith
    · unfold Audit.A2584s1.Case5 at hb
      obtain ⟨c, hc0, hc1, hTp, -⟩ := hb
      by_cases hc2 : c ≤ 1/2
      · have hcontra := (hTp (1/2) (1/2) h12 h12).2 (by
          rintro ⟨-, hnot⟩
          exact hnot ⟨hc2, by norm_num, hc2, by norm_num⟩)
        rw [Audit.A2584.tHalf_diag_zero (by norm_num) (by norm_num) (le_refl _), min_self] at hcontra
        norm_num at hcontra
      · have hcgt : (1/2 : ℝ) < c := lt_of_not_ge hc2
        set a : ℝ := (1/2 + c) / 2 with ha
        have ha0 : (0 : ℝ) < a := by rw [ha]; linarith
        have ha1 : a < 1 := by rw [ha]; linarith
        have hagt : (1/2 : ℝ) < a := by rw [ha]; linarith
        have haltc : a < c := by rw [ha]; linarith
        have haIcc : Audit.A2584s1.In01 a := ⟨ha0.le, ha1.le⟩
        have hcontra := (hTp a a haIcc haIcc).1 ⟨⟨ha0, ha1, ha0, ha1⟩, by rintro ⟨h1, -, -, -⟩; linarith⟩
        rw [Audit.A2584.tHalf_diag_self ha0 ha1 hagt] at hcontra
        linarith
    · unfold Audit.A2584s1.Case6 at hb
      have hcontra := (hb.1 (3/4) (3/4) h34 h34).1 ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      rw [Audit.A2584.tHalf_diag_self (by norm_num) (by norm_num) (by norm_num)] at hcontra
      norm_num at hcontra

end Sub.S2584s1
