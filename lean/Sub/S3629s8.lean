import Mathlib
import Audit.A3629
import Audit.A3629s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3629s8

theorem solution : Audit.A3629.claim_8 ↔ Audit.A3629s8.claim_1 := by
  have e_outer : ∀ (n : ℕ) (u v : Fin n → ℝ),
      Audit.A3629s8.outerC u v =
        Matrix.vecMulVec (fun i => (u i : ℂ)) (fun i => (v i : ℂ)) := by
    intro n u v
    ext i j
    simp [Audit.A3629s8.outerC, Matrix.vecMulVec]
  have e_quad : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℝ),
      Audit.A3629s8.quadC M u v =
        dotProduct (fun i => (v i : ℂ)) (M.mulVec (fun i => (u i : ℂ))) := by
    intro n M u v
    simp only [Audit.A3629s8.quadC, dotProduct, Matrix.mulVec]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have e_triple : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℝ),
      M * Audit.A3629s8.outerC u v * M =
        Matrix.vecMulVec (M.mulVec (fun i => (u i : ℂ)))
          (Matrix.vecMul (fun i => (v i : ℂ)) M) := by
    intro n M u v
    rw [e_outer n u v, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  unfold Audit.A3629.claim_8 Audit.A3629s8.claim_1
  constructor
  · intro h n A B hA hAB
    refine ⟨h.1 n A B hA hAB, ?_⟩
    intro Δ u v hB
    have hUnit : IsUnit (A + (Δ : ℂ) • Audit.A3629s8.outerC u v).det := by
      rw [← hB]
      exact hAB
    rw [e_outer n u v] at hUnit
    have h2 := h.2 n A Δ u v hA hUnit
    rw [e_triple n A⁻¹ u v, e_quad n A⁻¹ u v, e_outer n u v]
    exact h2
  · intro h
    constructor
    · intro n A B hA hAB
      exact (h n A B hA hAB).1
    · intro n A d u v hA hUnit
      have hUnit2 : IsUnit (A + (d : ℂ) • Audit.A3629s8.outerC u v).det := by
        rw [e_outer n u v]
        exact hUnit
      have hr := (h n A ((d : ℂ) • Audit.A3629s8.outerC u v) hA hUnit2).2 d u v rfl
      rw [e_triple n A⁻¹ u v, e_quad n A⁻¹ u v, e_outer n u v] at hr
      exact hr

end Sub.S3629s8
