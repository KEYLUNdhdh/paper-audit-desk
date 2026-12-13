import Mathlib
import Audit.A2878
import Audit.A2878s6

set_option autoImplicit false

namespace Sub.S2878s6

theorem solution : Audit.A2878.claim_6 ↔ Audit.A2878s6.claim_1 := by
  have hAfalse : ¬ Audit.A2878.claim_6 := Audit.A2878.refute_claim_6
  have hformula : ∀ b : Fin 2 → ℕ,
      Audit.A2878s6.multipartiteEdges b = (b 0 : ℝ) * (b 1 : ℝ) := by
    intro b
    have h01 : (0 : Fin 2) < 1 := by decide
    have h10 : ¬ ((1 : Fin 2) < 0) := by decide
    simp [Audit.A2878s6.multipartiteEdges, Fin.sum_univ_two, h01, h10]
  set a : Fin 2 → ℕ := fun i => if i = 0 then 5 else 6 with ha_def
  have ha0 : a 0 = 5 := by simp [ha_def]
  have ha1 : a 1 = 6 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [ha_def, h10]
  have ha0R : (a 0 : ℝ) = 5 := by rw [ha0]; norm_num
  have ha1R : (a 1 : ℝ) = 6 := by rw [ha1]; norm_num
  have hsum : (∑ i, a i) = 11 := by
    rw [Fin.sum_univ_two, ha0, ha1]
  have hmulti : Audit.A2878s6.multipartiteEdges a = 30 := by
    rw [hformula a, ha0R, ha1R]
    norm_num
  have htur_le : Audit.A2878s6.turanEdges 11 2 ≤ 30 := by
    unfold Audit.A2878s6.turanEdges
    refine csSup_le ⟨30, a, hsum, ?_⟩ ?_
    · exact hmulti.symm
    · intro x hx
      obtain ⟨b, hb_sum, rfl⟩ := hx
      rw [hformula b]
      have hb2 : b 0 + b 1 = 11 := by
        have h := hb_sum
        rw [Fin.sum_univ_two] at h
        exact h
      have hnat : b 0 * b 1 ≤ 30 := by
        have h0 : b 0 ≤ 11 := by omega
        interval_cases b 0 <;> omega
      exact_mod_cast hnat
  have hBfalse : ¬ Audit.A2878s6.claim_1 := by
    intro h
    have hle : Audit.A2878s6.turanEdges 11 2 - 2 * (0 : ℝ)
        ≤ Audit.A2878s6.multipartiteEdges a := by
      simpa [hmulti] using htur_le
    have hcon := h 11 2 0 a (by norm_num) (by norm_num) (by norm_num) hsum hle
    have hsq : (∑ i, ((a i : ℝ) - (11 : ℝ) / (2 : ℝ)) ^ 2) = 1 / 2 := by
      rw [Fin.sum_univ_two, ha0R, ha1R]
      norm_num
    linarith
  constructor
  · intro h
    exact False.elim (hAfalse h)
  · intro h
    exact False.elim (hBfalse h)

end Sub.S2878s6
