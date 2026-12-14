import Mathlib
import Audit.A3306
import Audit.A3306s25

set_option autoImplicit false

namespace Sub.S3306s25

theorem solution : Audit.A3306.claim_25 ↔ Audit.A3306s25.claim_1 := by
  have hD2 : Audit.A3306.D3L ^ 2 = -3 := by
    have h : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [Audit.A3306.D3L, mul_pow, Complex.I_sq, h]
    norm_num
  have hω3 : Audit.A3306.omegaL ^ 3 = 1 := by
    have e : Audit.A3306.omegaL ^ 3
        = ((-1) ^ 3 + 3 * (-1) ^ 2 * Audit.A3306.D3L
            + 3 * (-1) * Audit.A3306.D3L ^ 2 + Audit.A3306.D3L ^ 3) / 8 := by
      simp only [Audit.A3306.omegaL]
      ring
    have hD3 : Audit.A3306.D3L ^ 3 = -3 * Audit.A3306.D3L := by
      calc Audit.A3306.D3L ^ 3 = Audit.A3306.D3L ^ 2 * Audit.A3306.D3L := by ring
      _ = -3 * Audit.A3306.D3L := by rw [hD2]
    rw [e, hD3, hD2]
    ring
  have hωne : Audit.A3306.omegaL ≠ 1 := by
    intro h
    have h2 : Audit.A3306.D3L = 3 := by
      have h' : (-1 + Audit.A3306.D3L) / 2 = 1 := by
        have e : (-1 + Audit.A3306.D3L) / 2 = Audit.A3306.omegaL := by
          simp only [Audit.A3306.omegaL]
        rw [e, h]
      linear_combination 2 * h'
    have h3 : Audit.A3306.D3L ^ 2 = 9 := by
      rw [h2]
      norm_num
    rw [hD2] at h3
    norm_num at h3
  have hf0 : Audit.A3306.filteredL (3 * 1) 1 (0 : ℂ) = 0 := by
    simp only [Audit.A3306.filteredL, Nat.reduceDiv, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.choose_succ_succ, Nat.choose_zero_right,
      Nat.choose_one_right]
    norm_num
  have hf1 : Audit.A3306.filteredL (3 * 1) 1 (1 : ℂ) = 3 := by
    simp only [Audit.A3306.filteredL, Nat.reduceDiv, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.choose_succ_succ, Nat.choose_zero_right,
      Nat.choose_one_right, one_pow]
    norm_num
  have hs0 : (∑ k ∈ Finset.range 1, ((Nat.choose (3 * 1) (3 * k + 1) : ℂ)
      * (0 : ℂ) ^ (3 * k + 1))) = 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
  have hs1 : (∑ k ∈ Finset.range 1, ((Nat.choose (3 * 1) (3 * k + 1) : ℂ)
      * (1 : ℂ) ^ (3 * k + 1))) = 3 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_pow]
    norm_num [Nat.choose]
  constructor
  · intro h
    have h1 := h 1 0
    have h2 := h 1 1
    rw [hf0] at h1
    rw [hf1] at h2
    have hcontra : (0 : ℂ) = 3 := h1.trans h2.symm
    norm_num at hcontra
  · intro h
    have h1 := h 1 0 Audit.A3306.omegaL hω3 hωne
    have h2 := h 1 1 Audit.A3306.omegaL hω3 hωne
    rw [hs0] at h1
    rw [hs1] at h2
    have hcontra : (0 : ℂ) = 3 := h1.trans h2.symm
    norm_num at hcontra

end Sub.S3306s25
