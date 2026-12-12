import Mathlib
import Audit.A2587
import Audit.A2587s1

set_option autoImplicit false

namespace Sub.S2587s1

theorem solution : Audit.A2587.claim_1 ↔ Audit.A2587s1.claim_1 := by
  have hA : ¬ Audit.A2587.claim_1 := Audit.A2587.refute_claim_1
  have hB : ¬ Audit.A2587s1.claim_1 := by
    intro h
    have hTnormS : Audit.A2587s1.IsTNorm Audit.A2587.tHalf := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x y hx hy
        exact Set.mem_Icc.mp (Audit.A2587.tHalf_mem_Icc (Set.mem_Icc.mpr hx) (Set.mem_Icc.mpr hy))
      · intro x y hx hy
        exact Audit.A2587.tHalf_comm x y
      · intro x y z hx hy hz
        exact Audit.A2587.tHalf_assoc (Set.mem_Icc.mpr hx) (Set.mem_Icc.mpr hy) (Set.mem_Icc.mpr hz)
      · intro x y z hx hy hz hyz
        rw [Audit.A2587.tHalf_comm x y, Audit.A2587.tHalf_comm x z]
        exact Audit.A2587.tHalf_mono (Set.mem_Icc.mpr hy) (Set.mem_Icc.mpr hz) (Set.mem_Icc.mpr hx) hyz
      · intro x hx
        exact Audit.A2587.tHalf_one_right (Set.mem_Icc.mpr hx)
    have hFmapS : Audit.A2587s1.IsFn01 Audit.A2587.fHalf := by
      intro x y hx hy
      exact Set.mem_Icc.mp (Audit.A2587.tHalf_mem_Icc (Set.mem_Icc.mpr hx) (Audit.A2587.icc01_mul_mem (Set.mem_Icc.mpr hx) (Set.mem_Icc.mpr hy)))
    have hGenS : Audit.A2587s1.IsGenPseudo Audit.A2587.tHalf Audit.A2587.fHalf := by
      intro x y lam hx hy hlam
      exact Audit.A2587.tHalf_homog x y lam (Set.mem_Icc.mpr hx) (Set.mem_Icc.mpr hy) (Set.mem_Icc.mpr hlam)
    have hdisj := (h Audit.A2587.tHalf Audit.A2587.fHalf hTnormS hFmapS).mp hGenS
    rcases hdisj with hb | hb | hb | hb | hb | hb
    · have hcontra := hb.1 (1/4 : ℝ) (1/4 : ℝ) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      rw [Audit.A2587.tHalf_diag_zero (by norm_num) (by norm_num) (by norm_num), min_self] at hcontra
      norm_num at hcontra
    · obtain ⟨β, hβ, hTp, -⟩ := hb
      have hβne : β ≠ 0 := ne_of_gt hβ
      have hpos := hTp (3/4 : ℝ) (3/4 : ℝ) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have hcond : (0 : ℝ) < (3/4 : ℝ) ∧ (3/4 : ℝ) ≤ 1 ∧ (0 : ℝ) < (3/4 : ℝ) ∧ (3/4 : ℝ) ≤ 1 :=
        ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      rw [if_pos hcond, one_div] at hpos
      rw [Audit.A2587.tHalf_diag_self (by norm_num) (by norm_num) (by norm_num)] at hpos
      have hu2 : (3/4 : ℝ) ^ β + (3/4 : ℝ) ^ β - 1 = 2 * (3/4 : ℝ) ^ β - 1 := by ring
      rw [hu2] at hpos
      have hult1 : (3/4 : ℝ) ^ β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
      by_cases h2u : 2 * (3/4 : ℝ) ^ β - 1 ≤ 0
      · rw [max_eq_right h2u, Real.zero_rpow (inv_ne_zero hβne)] at hpos
        norm_num at hpos
      · have h2upos : (0 : ℝ) < 2 * (3/4 : ℝ) ^ β - 1 := lt_of_not_ge h2u
        rw [max_eq_left h2upos.le] at hpos
        have hraise := congrArg (fun z : ℝ => z ^ β) hpos
        rw [← Real.rpow_mul h2upos.le, inv_mul_cancel₀ hβne, Real.rpow_one] at hraise
        linarith
    · have hcontra := hb.1 (1/4 : ℝ) (1/4 : ℝ) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      rw [Audit.A2587.tHalf_diag_zero (by norm_num) (by norm_num) (by norm_num)] at hcontra
      norm_num at hcontra
    · obtain ⟨β, hβ, hTp, -⟩ := hb
      have hβne : β ≠ 0 := ne_of_lt hβ
      have hpos := hTp (3/4 : ℝ) (3/4 : ℝ) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have hcond : (0 : ℝ) < (3/4 : ℝ) ∧ (3/4 : ℝ) ≤ 1 ∧ (0 : ℝ) < (3/4 : ℝ) ∧ (3/4 : ℝ) ≤ 1 :=
        ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      rw [if_pos hcond, one_div] at hpos
      rw [Audit.A2587.tHalf_diag_self (by norm_num) (by norm_num) (by norm_num)] at hpos
      have hu2 : (3/4 : ℝ) ^ β + (3/4 : ℝ) ^ β - 1 = 2 * (3/4 : ℝ) ^ β - 1 := by ring
      rw [hu2] at hpos
      have hu1lt : (1 : ℝ) < (3/4 : ℝ) ^ β := by
        have h1 : ((3/4 : ℝ)⁻¹) ^ (-β) = (3/4 : ℝ) ^ β := by
          rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3/4), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3/4), inv_inv]
        rw [← h1]
        exact Real.one_lt_rpow (by norm_num) (by linarith)
      have h2upos : (0 : ℝ) < 2 * (3/4 : ℝ) ^ β - 1 := by linarith
      have hraise := congrArg (fun z : ℝ => z ^ β) hpos
      rw [← Real.rpow_mul h2upos.le, inv_mul_cancel₀ hβne, Real.rpow_one] at hraise
      linarith
    · obtain ⟨c, hc0, hc1, hTp, -⟩ := hb
      by_cases hc2 : c ≤ 1/2
      · have hcontra := hTp (1/2 : ℝ) (1/2 : ℝ) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        have hcond : ¬ (((0 : ℝ) < 1/2 ∧ (1/2 : ℝ) < 1 ∧ (0 : ℝ) < 1/2 ∧ (1/2 : ℝ) < 1) ∧
            ¬ (c ≤ 1/2 ∧ (1/2 : ℝ) < 1 ∧ c ≤ 1/2 ∧ (1/2 : ℝ) < 1)) := by
          rintro ⟨-, hnot⟩
          exact hnot ⟨hc2, by norm_num, hc2, by norm_num⟩
        rw [if_neg hcond, Audit.A2587.tHalf_diag_zero (by norm_num) (by norm_num) (by norm_num), min_self] at hcontra
        norm_num at hcontra
      · have hcgt : (1/2 : ℝ) < c := lt_of_not_ge hc2
        set a : ℝ := (1/2 + c) / 2 with ha
        have ha0 : (0 : ℝ) < a := by rw [ha]; linarith
        have ha1 : a < 1 := by rw [ha]; linarith
        have hagt : (1/2 : ℝ) < a := by rw [ha]; linarith
        have haltc : a < c := by rw [ha]; linarith
        have hcontra := hTp a a ⟨ha0.le, ha1.le⟩ ⟨ha0.le, ha1.le⟩
        have hcond : ((0 : ℝ) < a ∧ a < 1 ∧ (0 : ℝ) < a ∧ a < 1) ∧
            ¬ (c ≤ a ∧ a < 1 ∧ c ≤ a ∧ a < 1) :=
          ⟨⟨ha0, ha1, ha0, ha1⟩, by rintro ⟨h1, -, -, -⟩; linarith⟩
        rw [if_pos hcond, Audit.A2587.tHalf_diag_self ha0 ha1 hagt] at hcontra
        linarith
    · have hcontra := hb.1 (3/4 : ℝ) (3/4 : ℝ) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have hcond : (0 : ℝ) ≤ (3/4 : ℝ) ∧ (3/4 : ℝ) < 1 ∧ (0 : ℝ) ≤ (3/4 : ℝ) ∧ (3/4 : ℝ) < 1 :=
        ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      rw [if_pos hcond, Audit.A2587.tHalf_diag_self (by norm_num) (by norm_num) (by norm_num)] at hcontra
      norm_num at hcontra
  constructor
  · intro hh
    exact absurd hh hA
  · intro hh
    exact absurd hh hB

end Sub.S2587s1
