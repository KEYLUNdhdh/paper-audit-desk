import Mathlib
import Audit.A3770
import Audit.A3770s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3770s14

theorem solution : Audit.A3770.claim_14 ↔ Audit.A3770s14.claim_1 := by
  constructor
  · -- forward: strict monotonicity gives the weak inequality and the algebraic identities
    intro h n m1 m2 hn h0 h12 hne1 hne2
    have e1 : Audit.A3770s14.rhs8 n m1
        = 2 - 2 * n / (m1 + n) + n / (4 * (m1 + n) ^ 2) := by
      unfold Audit.A3770s14.rhs8
      field_simp
      ring
    have e2 : Audit.A3770s14.rhs8 n m2
        = 2 - 2 * n / (m2 + n) + n / (4 * (m2 + n) ^ 2) := by
      unfold Audit.A3770s14.rhs8
      field_simp
      ring
    have hle : Audit.A3770s14.rhs8 n m1 ≤ Audit.A3770s14.rhs8 n m2 := by
      rcases eq_or_lt_of_le h12 with heq | hlt
      · rw [heq]
      · have hm1 : m1 ∈ Set.Ici (0 : ℝ) := h0
        have hm2 : m2 ∈ Set.Ici (0 : ℝ) := le_trans h0 h12
        have hstrict := h n hn hm1 hm2 hlt
        rw [e1, e2]
        exact le_of_lt hstrict
    exact ⟨hle, e1, e2⟩
  · -- backward: prove strict monotonicity directly from the algebraic identity
    intro _ n hn m1 hm1 m2 hm2 hlt
    have h0 : (0 : ℝ) ≤ m1 := hm1
    have h0' : (0 : ℝ) ≤ m2 := hm2
    have ha : (0 : ℝ) < m1 + n := by linarith
    have hb : (0 : ℝ) < m2 + n := by linarith
    have hne1 : m1 + n ≠ 0 := ne_of_gt ha
    have hne2 : m2 + n ≠ 0 := ne_of_gt hb
    show 2 - 2 * n / (m1 + n) + n / (4 * (m1 + n) ^ 2)
        < 2 - 2 * n / (m2 + n) + n / (4 * (m2 + n) ^ 2)
    have key : (2 - 2 * n / (m2 + n) + n / (4 * (m2 + n) ^ 2))
        - (2 - 2 * n / (m1 + n) + n / (4 * (m1 + n) ^ 2))
        = n * (m2 - m1) * (8 * (m1 + n) * (m2 + n) - (m1 + m2 + 2 * n))
          / (4 * (m1 + n) ^ 2 * (m2 + n) ^ 2) := by
      field_simp
      ring
    have hbracket : (0 : ℝ) < 8 * (m1 + n) * (m2 + n) - (m1 + m2 + 2 * n) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ m1 + n - 4 by linarith)
        (show (0 : ℝ) ≤ m2 + n - 4 by linarith)]
    have hnum : (0 : ℝ) < n * (m2 - m1)
        * (8 * (m1 + n) * (m2 + n) - (m1 + m2 + 2 * n)) :=
      mul_pos (mul_pos (by linarith) (by linarith)) hbracket
    have hden : (0 : ℝ) < 4 * (m1 + n) ^ 2 * (m2 + n) ^ 2 :=
      mul_pos (mul_pos (by norm_num) (pow_pos ha 2)) (pow_pos hb 2)
    have hpos : (0 : ℝ) < n * (m2 - m1)
        * (8 * (m1 + n) * (m2 + n) - (m1 + m2 + 2 * n))
        / (4 * (m1 + n) ^ 2 * (m2 + n) ^ 2) := div_pos hnum hden
    rw [← sub_pos, key]
    exact hpos

end Sub.S3770s14
