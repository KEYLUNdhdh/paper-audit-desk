import Mathlib
import Audit.A3381
import Audit.A3381s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3381s4

theorem solution : Audit.A3381.claim_4 ↔ Audit.A3381s4.claim_1 := by
  refine iff_of_false ?_ ?_
  · intro h
    have hsc := h 2 ⊥ (fun i => if i = 0 then 1 else 0) (fun q => by
      simp [Audit.A3381.coloringCount, Finset.sum_range_succ])
    have hlt := hsc.2.1 1 (by decide) (by decide)
    simp at hlt
  · intro h
    have hsa := (h (Fin 1) ⊥).1 0 (by simp)
    have h0 : Audit.A3381s4.chromaticPolynomialCoefficient (Fin 1) (⊥ : SimpleGraph (Fin 1)) 0 = 0 := by
      simp [Audit.A3381s4.chromaticPolynomialCoefficient,
        Audit.A3381s4.chromaticPolynomialValue]
    rw [h0, zero_mul] at hsa
    exact lt_irrefl 0 hsa

end Sub.S3381s4
