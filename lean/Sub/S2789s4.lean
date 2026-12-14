import Mathlib
import Audit.A2789
import Audit.A2789s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2789s4

theorem solution : Audit.A2789.claim_4 ↔ Audit.A2789s4.claim_1 := by
  refine iff_of_false ?_ ?_
  · intro h
    obtain ⟨I, hgr, hnp, hval⟩ := h ℚ
    obtain ⟨m, hm1, hmb⟩ := hgr.2.2
    have hval0 : ∀ (J : Ideal (MvPolynomial (Fin 2) ℚ)),
        0 ≤ Audit.A2789.valMonomialIdeal
          (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) J := by
      intro J
      unfold Audit.A2789.valMonomialIdeal
      by_cases hset : ((fun f => Audit.A2789.valMonomialPoly
          (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) f) ''
          {f : MvPolynomial (Fin 2) ℚ | f ∈ J ∧ f ≠ 0}).Nonempty
      · apply le_csInf hset
        intro r hr
        obtain ⟨f, hf, rfl⟩ := hr
        unfold Audit.A2789.valMonomialPoly
        apply le_csInf
        · have hsupp : f.support.Nonempty :=
            MvPolynomial.support_nonempty.mpr hf.2
          obtain ⟨β, hβ⟩ := hsupp
          exact ⟨_, ⟨β, hβ, rfl⟩⟩
        · intro r hr
          obtain ⟨β, hβ, rfl⟩ := hr
          unfold Audit.A2789.innerProd
          apply Finset.sum_nonneg
          intro i _
          have hα : 0 ≤ (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) i := by
            by_cases hi : i = 0 <;> simp [hi]
          have hβ' : 0 ≤ (Audit.A2789.expToReal β) i := by
            unfold Audit.A2789.expToReal
            positivity
          exact mul_nonneg hβ' hα
      · rw [Set.not_nonempty_iff_eq_empty] at hset
        rw [hset, Real.sInf_empty]
    have hseq : 0 ≤ Audit.A2789.valMonomialSeq
        (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) I := by
      unfold Audit.A2789.valMonomialSeq
      apply le_csInf
      · exact ⟨_, ⟨m, hm1, hmb, rfl⟩⟩
      · intro r hr
        obtain ⟨m', hm'1, hm'b, rfl⟩ := hr
        have hmpos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'1
        exact div_nonneg (hval0 _) (le_of_lt hmpos)
    have hv := hval 1 0 (by norm_num) (by norm_num)
    have h3 : (2 : ℝ) * Real.sqrt (1 * 0) - 1 = -1 := by
      norm_num [Real.sqrt_zero]
    rw [h3] at hv
    linarith
  · intro h
    have h2 := h ℚ 1 0 (by norm_num) (by norm_num) (by norm_num)
    have hge : 0 ≤ Audit.A2789s4.gradedSequenceValue 1 0 := by
      unfold Audit.A2789s4.gradedSequenceValue
      apply le_csInf
      · refine ⟨0, ?_⟩
        refine ⟨(0, 1), ?_, by norm_num⟩
        show (0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (1 : ℝ) ∧ 1 ≤ ((0 : ℝ) + 1) * (1 : ℝ)
        norm_num
      · intro r hr
        obtain ⟨p, hp, rfl⟩ := hr
        have hp1 : 0 ≤ p.1 := hp.1
        simp only [one_mul, zero_mul, add_zero]
        exact hp1
    have h3 : (2 : ℝ) * Real.sqrt (1 * 0) - 1 = -1 := by
      norm_num [Real.sqrt_zero]
    rw [h3] at h2
    linarith

end Sub.S2789s4
