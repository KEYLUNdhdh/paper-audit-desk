import Mathlib
import Audit.A3770
import Audit.A3770s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3770s13

theorem solution : Audit.A3770.claim_13 ↔ Audit.A3770s13.claim_1 := by
  have key : ∀ (n m k : ℝ), 4 ≤ n → 0 ≤ m → (k = 2 ∨ n - k = 2) →
      ¬ Audit.A3770.condition7 n m k →
      2 - 4 / n = (n - 2) * 2 / n ∧ (n - 2) * 2 / n ≤ k * (n - k) / n ∧
      k * (n - k) / n ≤ 2 * m / (m + n) + n / (4 * (m + n) ^ 2) ∧
      2 * m / (m + n) + n / (4 * (m + n) ^ 2) =
        2 - 2 * n / (m + n) + n / (4 * (m + n) ^ 2) := by
    intro n m k hn hm hk hnot
    have hn_pos : (0 : ℝ) < n := by linarith
    have hn0 : n ≠ 0 := ne_of_gt hn_pos
    have hmn_pos : (0 : ℝ) < m + n := by linarith
    have hmn0 : m + n ≠ 0 := ne_of_gt hmn_pos
    have hprod0 : n * (m + n) ≠ 0 := mul_ne_zero hn0 hmn0
    have hsq0 : (m + n) ^ 2 ≠ 0 := pow_ne_zero 2 hmn0
    have hsq1 : (4 : ℝ) * (m + n) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hsq0
    have hle : k * (n - k) / n ^ 2 ≤
        2 * m / (n * (m + n)) + 1 / (4 * (m + n) ^ 2) := by
      apply le_of_not_gt
      exact hnot
    have eq1 : n * (k * (n - k) / n ^ 2) = k * (n - k) / n := by
      field_simp <;> ring
    have eq2 : n * (2 * m / (n * (m + n)) + 1 / (4 * (m + n) ^ 2)) =
        2 * m / (m + n) + n / (4 * (m + n) ^ 2) := by
      field_simp <;> ring
    have h3 : k * (n - k) / n ≤
        2 * m / (m + n) + n / (4 * (m + n) ^ 2) := by
      have hmul : n * (k * (n - k) / n ^ 2) ≤
          n * (2 * m / (n * (m + n)) + 1 / (4 * (m + n) ^ 2)) :=
        mul_le_mul_of_nonneg_left hle hn_pos.le
      rw [eq1, eq2] at hmul
      exact hmul
    refine ⟨?_, ?_, h3, ?_⟩
    · field_simp <;> ring
    · rcases hk with hk | hk
      · subst hk
        apply le_of_eq
        ring
      · have hkEq : k = n - 2 := by linarith
        subst hkEq
        apply le_of_eq
        ring
    · field_simp <;> ring
  constructor
  · intro _
    intro n m k hn hm hk1 hk2 hkor hineq
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hkR : (k : ℝ) = 2 ∨ (n : ℝ) - (k : ℝ) = 2 := by
      rcases hkor with h | h
      · left
        exact_mod_cast h
      · right
        have h2 : ((n - k : ℕ) : ℝ) = 2 := by exact_mod_cast h
        rw [Nat.cast_sub hk2] at h2
        exact h2
    have hnotR : ¬ Audit.A3770.condition7 (n : ℝ) (m : ℝ) (k : ℝ) := by
      intro hgt
      exact not_lt.mpr hineq hgt
    exact key (n : ℝ) (m : ℝ) (k : ℝ) hnR hmR hkR hnotR
  · intro _
    intro n m k hn hm hkor hnot
    exact key n m k hn hm hkor hnot

end Sub.S3770s13
