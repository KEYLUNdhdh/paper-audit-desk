import Mathlib
import Audit.A3924
import Audit.A3924s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3924s1

theorem solution : Audit.A3924.claim_1 ↔ Audit.A3924s1.claim_1 := by
  constructor
  · intro h l₀ l₁ l₂ l₃ l₄ l₅ _ _ _ _ _ _ h1 h2
    exact ⟨h1, h1.trans h2⟩
  · intro _ η
    have hs : (0:ℝ) < Audit.A3924.sin60 := by
      have h3 : (0:ℝ) < 3 := by norm_num
      have hsqrt : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr h3
      have hdef : Audit.A3924.sin60 = Real.sqrt 3 / 2 := rfl
      rw [hdef]; positivity
    have hx := congrArg Prod.fst η.closed
    have hy := congrArg Prod.snd η.closed
    simp only [Prod.fst_sum, Prod.smul_fst, Fin.sum_univ_six] at hx
    simp only [Prod.snd_sum, Prod.smul_snd, Fin.sum_univ_six] at hy
    simp only [Audit.A3924.hexDir, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_succ, Fin.isValue,
      Matrix.cons_val_two, Matrix.cons_val_three] at hx hy
    norm_num at hx hy
    have hsne : Audit.A3924.sin60 ≠ 0 := ne_of_gt hs
    have hx2 : η.len 1 + η.len 2 = η.len 4 + η.len 5 := by
      have hmul : Audit.A3924.sin60 * (η.len 4 + η.len 5 - (η.len 1 + η.len 2)) = 0 := by
        linarith [hx]
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h hsne
      · linarith
    have h1 : η.len 3 - η.len 0 = η.len 1 - η.len 4 := by
      have h2 : η.len 5 - η.len 2 = η.len 1 - η.len 4 := by linarith
      linarith [hy, h2]
    have h2 : η.len 3 - η.len 0 = η.len 5 - η.len 2 := by
      linarith [h1, hx2]
    exact ⟨h1, h2⟩

end Sub.S3924s1
