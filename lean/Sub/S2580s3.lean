import Mathlib
import Audit.A2580
import Audit.A2580s3

set_option autoImplicit false

namespace Sub.S2580s3

theorem solution : Audit.A2580.claim_3 ↔ Audit.A2580s3.claim_1 := by
  have hout : ∀ (d : ℕ) (u v : Fin d → ℂ),
      Audit.A2580s3.outerProd u v =
        Matrix.replicateCol (Fin 1) u * Matrix.replicateRow (Fin 1) (star v) := by
    intro d u v
    ext i j
    simp [Audit.A2580s3.outerProd, Matrix.mul_apply]
  have hsum : ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (u v : Fin d → ℂ),
      (∑ j, star (v j) * Matrix.mulVec (Inv.inv A) u j) =
        (Matrix.replicateRow (Fin 1) (star v) * A⁻¹ * Matrix.replicateCol (Fin 1) u) 0 0 := by
    intro d A u v
    calc
      (∑ j, star (v j) * Matrix.mulVec (Inv.inv A) u j)
          = ∑ j, ∑ k, star (v j) * (A⁻¹ j k * u k) := by
            apply Finset.sum_congr rfl
            intro j _
            simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      _ = ∑ k, ∑ j, star (v j) * (A⁻¹ j k * u k) := by
            rw [Finset.sum_comm]
      _ = (Matrix.replicateRow (Fin 1) (star v) * A⁻¹ * Matrix.replicateCol (Fin 1) u) 0 0 := by
            simp [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  constructor
  · intro h d A u v hA
    have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hh := h d A u v hd
    rw [hout d u v, hsum d A u v]
    exact hh
  · intro h d A u v hd
    have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hd
    have hh := h d A u v hA
    rw [← hout d u v, ← hsum d A u v]
    exact hh

end Sub.S2580s3
