import Mathlib
import Audit.A2678
import Audit.A2678s3

set_option autoImplicit false

namespace Sub.S2678s3

theorem solution : Audit.A2678.claim_3 ↔ Audit.A2678s3.claim_1 := by
  have e1 : ∀ (d : ℕ) (u v : Fin d → ℂ),
      Matrix.replicateCol (Fin 1) u * Matrix.replicateRow (Fin 1) (star v) =
        Matrix.of fun i j => u i * star (v j) := by
    intro d u v
    ext i j
    simp [Matrix.mul_apply]
  have e2 : ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (u v : Fin d → ℂ),
      (Matrix.replicateRow (Fin 1) (star v) * A⁻¹ *
        Matrix.replicateCol (Fin 1) u) 0 0 =
        ∑ i, ∑ j, star (v i) * (A⁻¹ i j * u j) := by
    intro d A u v
    simp only [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Pi.star_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  constructor
  · intro h d A hA u v
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hh := h d A u v hdet
    rw [← e1 d u v, ← e2 d A u v]
    exact hh
  · intro h d A u v hdet
    have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdet
    have hh := h d A hA u v
    rw [e1 d u v, e2 d A u v]
    exact hh

end Sub.S2678s3
