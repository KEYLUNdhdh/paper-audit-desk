import Mathlib
import Audit.A3816
import Audit.A3816s69

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s69

theorem solution : Audit.A3816.claim_69 ↔ Audit.A3816s69.claim_1 := by
  have key : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (∃ (r : ℕ) (B : Matrix (Fin n) (Fin r) ℝ), (∀ i p, 0 ≤ B i p) ∧
        ∀ i j, A i j = ∑ p, B i p * B j p) ↔
      (∃ (r : ℕ) (B : Matrix (Fin n) (Fin r) ℝ), (∀ i p, 0 ≤ B i p) ∧
        A = B * B.transpose) := by
    intro n A
    constructor
    · rintro ⟨r, B, hB, h⟩
      refine ⟨r, B, hB, ?_⟩
      funext i j
      rw [h i j]
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    · rintro ⟨r, B, hB, h⟩
      refine ⟨r, B, hB, ?_⟩
      intro i j
      have h2 := congrFun (congrFun h i) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using h2
  constructor
  · intro h n A hsym
    exact Iff.trans (h n A hsym) (key n A)
  · intro h n A hsym
    exact Iff.trans (h n A hsym) (key n A).symm

end Sub.S3816s69
