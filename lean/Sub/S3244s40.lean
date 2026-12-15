import Mathlib
import Audit.A3244
import Audit.A3244s40

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3244s40

theorem solution : Audit.A3244.claim_40 ↔ Audit.A3244s40.claim_1 := by
  have hsqrt3 : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
    have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    exact_mod_cast hs
  have hD : Audit.A3244.D3L ^ 2 = -3 := by
    have hdef : Audit.A3244.D3L = Complex.I * (Real.sqrt 3 : ℂ) := rfl
    rw [hdef, mul_pow, hsqrt3]
    simp
  have hω2 : 2 * Audit.A3244.omegaL + 1 = Audit.A3244.D3L := by
    unfold Audit.A3244.omegaL
    ring
  have hωrel : Audit.A3244.omegaL ^ 2 + Audit.A3244.omegaL + 1 = 0 := by
    have hsq : (2 * Audit.A3244.omegaL + 1) ^ 2 = -3 := by
      rw [hω2]
      exact hD
    linear_combination hsq / 4
  have hω3 : Audit.A3244.omegaL ^ 3 = 1 := by
    linear_combination (Audit.A3244.omegaL - 1) * hωrel
  have hnotL : ¬ Audit.A3244.claim_40 := by
    intro h
    have h0 := h 0
    have h2 := h0.2.1
    have hsteps : Audit.A3244.stepsL 3 2 (3 * 0 + 2) = 1 := by
      norm_num [Audit.A3244.stepsL]
    have hexp : Audit.A3244.omegaL ^ 2 * (1 - Audit.A3244.omegaL) ^ 2 + Audit.A3244.omegaL * (1 - Audit.A3244.omegaL ^ 2) ^ 2 = -6 := by
      linear_combination (Audit.A3244.omegaL ^ 2 + 1) * hωrel + (Audit.A3244.omegaL ^ 2 - 5) * hω3
    rw [hsteps] at h2
    simp only [pow_zero, mul_one, Nat.cast_one] at h2
    rw [hexp] at h2
    norm_num at h2
  have hs3sq : Audit.A3244s40.s3 ^ 2 = -3 := by
    have hdef : Audit.A3244s40.s3 = (Real.sqrt 3 : ℂ) * Complex.I := rfl
    rw [hdef, mul_pow, hsqrt3]
    simp
  have hωc2 : 2 * Audit.A3244s40.ωc + 1 = Audit.A3244s40.s3 := by
    apply Complex.ext <;> simp [Audit.A3244s40.ωc, Audit.A3244s40.s3] <;> ring
  have hωcrel : Audit.A3244s40.ωc ^ 2 + Audit.A3244s40.ωc + 1 = 0 := by
    have hsq : (2 * Audit.A3244s40.ωc + 1) ^ 2 = -3 := by
      rw [hωc2]
      exact hs3sq
    linear_combination hsq / 4
  have hωc3 : Audit.A3244s40.ωc ^ 3 = 1 := by
    linear_combination (Audit.A3244s40.ωc - 1) * hωcrel
  have hnotR : ¬ Audit.A3244s40.claim_1 := by
    intro h
    have h1 := (h 1 (by norm_num)).1
    have hLhs : (∑ k ∈ Finset.range 1, (Nat.choose (3 * 1) (3 * k + 1) : ℂ) * (-1 : ℂ) ^ ((k : ℤ) - 1)) = -3 := by
      norm_num [Finset.sum_range_succ]
    have hbase1 : 1 + Audit.A3244s40.ωc = -Audit.A3244s40.ωc ^ 2 := by
      linear_combination hωcrel
    have hbase2 : 1 + Audit.A3244s40.ωc ^ 2 = -Audit.A3244s40.ωc := by
      linear_combination hωcrel
    have hc1 : (1 + Audit.A3244s40.ωc) ^ 3 = -1 := by
      rw [hbase1]
      linear_combination (-(Audit.A3244s40.ωc ^ 3 + 1)) * hωc3
    have hc2 : (1 + Audit.A3244s40.ωc ^ 2) ^ 3 = -1 := by
      rw [hbase2]
      linear_combination -hωc3
    have hωc4 : Audit.A3244s40.ωc ^ 4 = Audit.A3244s40.ωc := by
      linear_combination Audit.A3244s40.ωc * hωc3
    have hRhs : 1 / 3 * ∑ j ∈ Finset.range 3, Audit.A3244s40.ωc ^ (2 * j) * (1 + Audit.A3244s40.ωc ^ j) ^ (3 * 1) = 3 := by
      norm_num [Finset.sum_range_succ, hc1, hc2, hωc4]
      linear_combination -hωcrel / 3
    rw [hLhs, hRhs] at h1
    norm_num at h1
  constructor
  · intro h
    exact False.elim (hnotL h)
  · intro h
    exact False.elim (hnotR h)

end Sub.S3244s40
