import Mathlib
import Audit.A3267
import Audit.A3267s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3267s4

theorem solution : Audit.A3267.claim_4 ↔ Audit.A3267s4.claim_1 := by
  have key : ∀ x : Fin 7 → ℚ,
      (((-5) * x 0 - 5 * x 2 - x 4 = 0) ∧
       (-2 * x 1 + 2 * x 3 - 2 * x 4 = 0) ∧
       (2 * x 0 - 2 * x 1 + x 2 = 0) ∧
       (2 * x 2 + x 3 = 0) ∧
       (-x 0 - 2 * x 1 + x 2 + x 4 = 0) ∧
       (4 * x 1 - x 5 - x 6 = 0)) ↔
      Matrix.mulVec Audit.A3267s4.mat3 x = 0 := by
    intro x
    constructor
    · intro h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      funext i
      fin_cases i <;>
        simp [Audit.A3267s4.mat3, Matrix.mulVec, dotProduct, Fin.sum_univ_seven] <;>
        linarith
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      have h3 := congrFun h 3
      have h4 := congrFun h 4
      have h5 := congrFun h 5
      simp [Audit.A3267s4.mat3, Matrix.mulVec, dotProduct, Fin.sum_univ_seven] at h0 h1 h2 h3 h4 h5
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  unfold Audit.A3267.claim_4 Audit.A3267s4.claim_1
  constructor
  · intro h x
    exact (key x).symm.trans (h x)
  · intro h x
    exact (key x).trans (h x)

end Sub.S3267s4
