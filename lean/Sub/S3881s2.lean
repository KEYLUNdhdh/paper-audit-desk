import Mathlib
import Audit.A3881
import Audit.A3881s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3881s2

theorem solution : Audit.A3881.claim_2 ↔ Audit.A3881s2.claim_1 := by
  have hT : (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ).transpose
      = Matrix.diagonal ![1, 0] := Matrix.diagonal_transpose _
  have hId : (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
      * Matrix.diagonal ![1, 0] = Matrix.diagonal ![1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  have hTr : Matrix.trace (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
      = ((1 : ℕ) : ℝ) := by
    simp [Matrix.trace, Matrix.diagonal_apply, Fin.sum_univ_two]
  have hsum1 : (∑ i : Fin 2, ∑ j : Fin 2,
      ((Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j
        - ((1 : ℝ) / (2 : ℝ)) * (if i = j then 1 else 0)) ^ 2) = 1 / 2 := by
    norm_num [Fin.sum_univ_two, Matrix.diagonal_apply]
  have hsum2 : (∑ i : Fin 2, ∑ j : Fin 2,
      ((Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
        - ((1 : ℝ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j ^ 2) = 1 / 2 := by
    norm_num [Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply]
  constructor
  · intro h
    exfalso
    obtain ⟨-, -, h3⟩ := h 2 1 (by norm_num) (by norm_num) (by norm_num)
      (Matrix.diagonal ![1, 0]) (Matrix.diagonal ![1, 0]) hT hId hTr hT hId hTr
    unfold Audit.A3881.frobSq at h3
    rw [show (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = (1 : ℝ) / 2 by norm_num] at h3
    rw [hsum2] at h3
    norm_num at h3
  · intro h
    exfalso
    obtain ⟨-, h2⟩ := h 2 1 (by norm_num)
      (Matrix.diagonal ![1, 0]) (Matrix.diagonal ![1, 0]) hT hId hTr hT hId hTr
    rw [show (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = (1 : ℝ) / (2 : ℝ) by norm_num] at h2
    rw [hsum1] at h2
    norm_num at h2

end Sub.S3881s2
