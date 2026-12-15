import Mathlib
import Audit.A3835
import Audit.A3835s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3835s14

theorem solution : Audit.A3835.claim_14 ↔ Audit.A3835s14.claim_1 := by
  have hdiff : ∀ n m1 m2 : ℝ, 4 ≤ n → 0 ≤ m1 → m1 ≤ m2 →
      (2 - 2*n/(m2+n) + n/(4*(m2+n)^2)) - (2 - 2*n/(m1+n) + n/(4*(m1+n)^2))
        = n*(m2-m1)*(8*(m1+n)*(m2+n)-(m1+n)-(m2+n))/(4*(m1+n)^2*(m2+n)^2) := by
    intro n m1 m2 hn h0 h12
    have ht1 : (m1+n) ≠ 0 := by
      have h : (0:ℝ) < m1+n := by linarith
      exact ne_of_gt h
    have ht2 : (m2+n) ≠ 0 := by
      have h : (0:ℝ) < m2+n := by linarith
      exact ne_of_gt h
    field_simp
    ring
  have h8 : ∀ n m1 m2 : ℝ, 4 ≤ n → 0 ≤ m1 → m1 ≤ m2 →
      0 < 8*(m1+n)*(m2+n)-(m1+n)-(m2+n) := by
    intro n m1 m2 hn h0 h12
    have ht1 : (0:ℝ) < m1+n := by linarith
    have ht2 : (0:ℝ) < m2+n := by linarith
    have e : 8*(m1+n)*(m2+n)-(m1+n)-(m2+n)
        = (m1+n)*(4*(m2+n)-1) + (m2+n)*(4*(m1+n)-1) := by ring
    rw [e]
    have g1 : (0:ℝ) < (m1+n)*(4*(m2+n)-1) := mul_pos ht1 (by linarith)
    have g2 : (0:ℝ) < (m2+n)*(4*(m1+n)-1) := mul_pos ht2 (by linarith)
    linarith
  have hstrict : ∀ n m1 m2 : ℝ, 4 ≤ n → 0 ≤ m1 → m1 < m2 →
      (2 - 2*n/(m1+n) + n/(4*(m1+n)^2)) < (2 - 2*n/(m2+n) + n/(4*(m2+n)^2)) := by
    intro n m1 m2 hn h0 hlt
    have h12 : m1 ≤ m2 := le_of_lt hlt
    have hd := hdiff n m1 m2 hn h0 h12
    have ht1 : (0:ℝ) < m1+n := by linarith
    have ht2 : (0:ℝ) < m2+n := by linarith
    have hnum : (0:ℝ) < n*(m2-m1)*(8*(m1+n)*(m2+n)-(m1+n)-(m2+n)) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (h8 n m1 m2 hn h0 h12)
    have hden : (0:ℝ) < 4*(m1+n)^2*(m2+n)^2 :=
      mul_pos (mul_pos (by norm_num) (pow_pos ht1 2)) (pow_pos ht2 2)
    have hpos : (0:ℝ) < (2 - 2*n/(m2+n) + n/(4*(m2+n)^2))
        - (2 - 2*n/(m1+n) + n/(4*(m1+n)^2)) := by
      rw [hd]
      exact div_pos hnum hden
    linarith
  constructor
  · intro _
    intro n m1 m2 hn h0 h12 hne1 hne2
    have eq1 : Audit.A3835s14.rhs8 n m1
        = 2 - 2*n/(m1+n) + n/(4*(m1+n)^2) := by
      unfold Audit.A3835s14.rhs8
      field_simp
      ring
    have eq2 : Audit.A3835s14.rhs8 n m2
        = 2 - 2*n/(m2+n) + n/(4*(m2+n)^2) := by
      unfold Audit.A3835s14.rhs8
      field_simp
      ring
    refine ⟨?_, eq1, eq2⟩
    rw [eq1, eq2]
    rcases h12.eq_or_lt with heq | hlt
    · subst heq
      exact le_refl _
    · exact le_of_lt (hstrict n m1 m2 hn h0 hlt)
  · intro _
    intro n hn
    intro m1 hm1 m2 hm2 hlt
    exact hstrict n m1 m2 hn (Set.mem_Ici.mp hm1) hlt

end Sub.S3835s14
