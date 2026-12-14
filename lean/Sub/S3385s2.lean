import Mathlib
import Audit.A3385
import Audit.A3385s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3385s2

theorem solution : Audit.A3385.claim_2 ↔ Audit.A3385s2.claim_1 := by
  have h2 : Audit.A3385.claim_2 := by
    intro m s k _
    have hM : (m : ℝ) ^ m ≠ 0 := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp
      · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm))
    have hP : ∏ i, (Nat.factorial (k i) : ℝ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    show (Nat.factorial m : ℝ) / ((m : ℝ) ^ m * ∏ i, (Nat.factorial (k i) : ℝ)) *
        ∏ i, (k i : ℝ) ^ (k i) =
      (Nat.factorial m : ℝ) / (m : ℝ) ^ m *
        ∏ i, ((k i : ℝ) ^ (k i) / (Nat.factorial (k i) : ℝ))
    rw [Finset.prod_div_distrib]
    field_simp
  have h1 : Audit.A3385s2.claim_1 := by
    intro m s k _
    have hM : (m : ℝ) ^ m ≠ 0 := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp
      · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm))
    have hP : ∏ i, (Nat.factorial (k i) : ℝ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Finset.prod_div_distrib]
    field_simp
  exact iff_of_true h2 h1

end Sub.S3385s2
