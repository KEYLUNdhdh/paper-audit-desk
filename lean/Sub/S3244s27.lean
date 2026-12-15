import Mathlib
import Audit.A3244
import Audit.A3244s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3244s27

theorem solution : Audit.A3244.claim_27 ↔ Audit.A3244s27.claim_1 := by
  have h3r : (0 : ℝ) ≤ 3 := by norm_num
  have hsc : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h3r]
    norm_num
  have ht2 : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
    rw [mul_pow, Complex.I_sq, hsc]; ring
  have ht3 : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 3
      = -3 * (Complex.I * (Real.sqrt 3 : ℂ)) := by
    calc (Complex.I * (Real.sqrt 3 : ℂ)) ^ 3
        = (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 * (Complex.I * (Real.sqrt 3 : ℂ)) := by ring
    _ = -3 * (Complex.I * (Real.sqrt 3 : ℂ)) := by rw [ht2]
  have hωform : Audit.A3244s27.ωc = (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by
    apply Complex.ext <;> simp [Audit.A3244s27.ωc] <;> ring
  have hω : Audit.A3244.omegaL = Audit.A3244s27.ωc := by
    rw [hωform]
    apply Complex.ext
    · simp [Audit.A3244.omegaL, Audit.A3244.D3L]
    · simp [Audit.A3244.omegaL, Audit.A3244.D3L]
  have hωc3 : Audit.A3244s27.ωc ^ 3 = 1 := by
    rw [hωform]
    have h : ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 3
        = ((Complex.I * (Real.sqrt 3 : ℂ)) ^ 3 - 3 * (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2
          + 3 * (Complex.I * (Real.sqrt 3 : ℂ)) - 1) / 8 := by ring
    rw [h, ht3, ht2]; ring
  have hωc2 : Audit.A3244s27.ωc ^ 2 + Audit.A3244s27.ωc = -1 := by
    rw [hωform]
    have h : ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 2
        = ((Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 - 2 * (Complex.I * (Real.sqrt 3 : ℂ)) + 1) / 4 := by
      ring
    rw [h, ht2]; ring
  have h1ωc : (1 + Audit.A3244s27.ωc) ^ 3 = -1 := by
    rw [hωform]
    have h : (1 + (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 3
        = ((Complex.I * (Real.sqrt 3 : ℂ)) ^ 3 + 3 * (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2
          + 3 * (Complex.I * (Real.sqrt 3 : ℂ)) + 1) / 8 := by ring
    rw [h, ht3, ht2]; ring
  have h2ωc : (1 + Audit.A3244s27.ωc ^ 2) ^ 3 = -1 := by
    have hω2 : Audit.A3244s27.ωc ^ 2 = (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by
      rw [hωform]
      have h : ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 2
          = ((Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 - 2 * (Complex.I * (Real.sqrt 3 : ℂ)) + 1) / 4 := by
        ring
      rw [h, ht2]; ring
    rw [hω2]
    have h : (1 + (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 3
        = (-((Complex.I * (Real.sqrt 3 : ℂ)) ^ 3) + 3 * (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2
          - 3 * (Complex.I * (Real.sqrt 3 : ℂ)) + 1) / 8 := by ring
    rw [h, ht3, ht2]; ring
  have key : ∀ ω : ℂ, ω ^ 3 = 1 → ω ^ 2 + ω = -1 →
      (1 + ω) ^ 3 = -1 → (1 + ω ^ 2) ^ 3 = -1 →
      (1 / 3 : ℂ) * ∑ j ∈ Finset.range 3, ω ^ (2 * j) * (1 + ω ^ j) ^ 3 = 3 := by
    intro ω h3 h2 h1 hw
    have h4 : ω ^ 4 = ω := by
      calc ω ^ 4 = ω ^ 3 * ω := by ring
      _ = ω := by rw [h3]; ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    rw [show 2 * 2 = 4 from by norm_num, show 2 * 1 = 2 from by norm_num,
      show 2 * 0 = 0 from by norm_num, h4, pow_zero, pow_one, h1, hw,
      show ((1 : ℂ) + 1) ^ 3 = 8 from by norm_num]
    linear_combination (-1 / 3 : ℂ) * h2
  have hS : (1 / 3 : ℂ) * ∑ j ∈ Finset.range 3,
      Audit.A3244s27.ωc ^ (2 * j) * (1 + Audit.A3244s27.ωc ^ j) ^ 3 = 3 :=
    key _ hωc3 hωc2 h1ωc h2ωc
  have hL : ∑ k ∈ Finset.range 1, (Nat.choose (3 * 1) (3 * k + 1) : ℂ)
      * (-1 : ℂ) ^ ((k : ℤ) - 1) = -3 := by
    rw [Finset.sum_range_one]
    norm_num
  have hnot2 : ¬ Audit.A3244s27.claim_1 := by
    intro h
    have h1 := (h 1 (le_refl 1)).1
    rw [hL, hS] at h1
    norm_num at h1
  have hnot1 : ¬ Audit.A3244.claim_27 := by
    intro h
    have h1 := h 1
    have hsteps : Audit.A3244.stepsL 3 1 (3 * 1) = 3 := by decide
    have hmean : Audit.A3244.complexMeanL (3 * 1) 1 1 = 3 := by
      have e : Audit.A3244.complexMeanL (3 * 1) 1 1
          = (1 / 3 : ℂ) * ∑ j ∈ Finset.range 3,
            Audit.A3244s27.ωc ^ (2 * j) * (1 + Audit.A3244s27.ωc ^ j) ^ 3 := by
        unfold Audit.A3244.complexMeanL
        rw [hω]
        apply congrArg _
        apply Finset.sum_congr rfl
        intro j _
        rw [show 3 - 1 = 2 from by norm_num, mul_one, ← pow_mul, mul_comm 2 j]
      rw [e, hS]
    rw [hsteps, hmean] at h1
    norm_num at h1
  exact iff_of_false hnot1 hnot2

end Sub.S3244s27
