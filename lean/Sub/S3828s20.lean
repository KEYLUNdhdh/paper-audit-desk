import Mathlib
import Audit.A3828
import Audit.A3828s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3828s20

theorem solution : Audit.A3828.claim_20 ↔ Audit.A3828s20.claim_1 := by
  have h2 : (2 : ℝ) * Real.exp (-2) < 1 := by
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (2 : ℝ)
      linarith
    have heq : (2 : ℝ) * Real.exp (-2) = 2 / Real.exp 2 := by
      rw [Real.exp_neg]
      ring
    rw [heq, div_lt_one (Real.exp_pos 2)]
    linarith
  have notA : ¬ Audit.A3828.claim_20 := by
    intro h
    have hP : ∀ i : Fin 1, Audit.A3828.bsProbability (fun _ : Fin 1 => (1 : ℝ)) := by
      intro i
      refine ⟨fun _ => zero_le_one, ?_⟩
      simp
    have hρ : Audit.A3828.bsProbability (fun _ : Fin 1 => (1 : ℝ)) := by
      refine ⟨fun _ => zero_le_one, ?_⟩
      simp
    have hx : (fun _ : Fin (1 * 1) => (0 : Fin 1)) ∈
        Audit.A3828.bsSupportedFrequencyWindow (fun _ : Fin 1 => (1 : ℝ)) (1 * 1) (1 : ℝ) := by
      have hcount : ∀ a : Fin 1,
          Audit.A3828.bsFrequencyCount (fun _ : Fin (1 * 1) => (0 : Fin 1)) a = 1 := by
        intro a
        have ha : a = 0 := by
          fin_cases a
          rfl
        subst ha
        simp [Audit.A3828.bsFrequencyCount]
      simp only [Audit.A3828.bsSupportedFrequencyWindow, Finset.mem_filter, Finset.mem_univ,
        true_and]
      intro a
      have ha : a = 0 := by
        fin_cases a
        rfl
      subst ha
      rw [hcount 0]
      norm_num
    have key := h 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ : Fin 1 => fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
      (fun _ : Fin (1 * 1) => (0 : Fin 1)) (0 : Fin 1) (1 : ℝ) (1 : ℝ)
      hP hρ hx (by norm_num) (by norm_num)
    have hsum : (∑ y : Fin (1 * 1) → Fin 1,
        if |(Audit.A3828.bsFrequencyCount y (0 : Fin 1) : ℝ) -
            Audit.A3828.bsOutputFrequencyMean (fun _ : Fin 1 => fun _ : Fin 1 => (1 : ℝ))
              (fun _ : Fin (1 * 1) => (0 : Fin 1)) (0 : Fin 1)| < (1 : ℝ) * ((1 * 1 : ℕ) : ℝ)
        then Audit.A3828.bsIndependentOutputWeight (fun _ : Fin 1 => fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin (1 * 1) => (0 : Fin 1)) y else 0) = 1 := by
      rw [Fintype.sum_unique]
      have hcount : Audit.A3828.bsFrequencyCount (default : Fin (1 * 1) → Fin 1) (0 : Fin 1) = 1 := by
        simp [Audit.A3828.bsFrequencyCount]
      have hmean : Audit.A3828.bsOutputFrequencyMean (fun _ : Fin 1 => fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin (1 * 1) => (0 : Fin 1)) (0 : Fin 1) = 1 := by
        simp [Audit.A3828.bsOutputFrequencyMean]
      have hweight : Audit.A3828.bsIndependentOutputWeight (fun _ : Fin 1 => fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin (1 * 1) => (0 : Fin 1)) (default : Fin (1 * 1) → Fin 1) = 1 := by
        simp [Audit.A3828.bsIndependentOutputWeight]
      rw [hcount, hmean, hweight]
      norm_num
    rw [hsum] at key
    norm_num at key
    linarith
  have notB : ¬ Audit.A3828s20.claim_1 := by
    intro h
    have key := h (MeasureTheory.Measure.dirac 0) (fun _ => (0 : ℝ)) 0 0 1 1 1
    have hset : {r : ℕ | |(0 : ℝ) - (0 + 0) * (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))| <
        (1 : ℝ) * (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))} = Set.univ := by
      ext r
      simp
    rw [hset] at key
    rw [MeasureTheory.measure_univ, ENNReal.toReal_one] at key
    have hexp : -2 * (1 : ℝ) ^ 2 * (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) = -2 := by norm_num
    rw [hexp] at key
    linarith
  exact iff_of_false notA notB

end Sub.S3828s20
