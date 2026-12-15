import Mathlib
import Audit.A3894
import Audit.A3894s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3894s2

theorem solution : Audit.A3894.claim_2 ↔ Audit.A3894s2.claim_1 := by
  have hT : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).transpose =
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
  have hM : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hTr : Matrix.trace (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      ((1 : ℕ) : ℝ) := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  constructor
  · intro h
    obtain ⟨_, _, hC⟩ := h 2 1 (by norm_num) (by norm_num) (by norm_num)
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) hT hM hTr hT hM hTr
    simp [Audit.A3894.frobSq, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons] at hC
    norm_num at hC
  · intro h
    obtain ⟨_, hC⟩ := h 2 1 (by norm_num)
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) hT hM hTr hT hM hTr
    simp [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at hC
    norm_num at hC

end Sub.S3894s2
