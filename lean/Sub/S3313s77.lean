import Mathlib
import Audit.A3313
import Audit.A3313s77

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3313s77

theorem solution : Audit.A3313.claim_77 ↔ Audit.A3313s77.claim_1 := by
  refine iff_of_false ?_ ?_
  · intro h
    have h2 := h 2 (by norm_num)
    have h0 : (0 : ℝ) ∈ Audit.A3313.sgSpec (Audit.A3313.sgK 2) := by
      rw [h2]
      simp
    have hroot : (Audit.A3313.sgK 2).charpoly.IsRoot 0 :=
      Polynomial.isRoot_of_mem_roots h0
    rw [Polynomial.IsRoot.def, Matrix.charpoly, ← Polynomial.coe_evalRingHom,
      RingHom.map_det] at hroot
    have hdet : ((Polynomial.evalRingHom 0).mapMatrix
        (Matrix.charmatrix (Audit.A3313.sgK 2))).det = -1 := by
      rw [Matrix.det_fin_two]
      simp [Audit.A3313.sgK, Matrix.charmatrix]
    rw [hdet] at hroot
    norm_num at hroot
  · intro h
    have h1 := (h 1 (fun _ => 1) (by norm_num)).2
    simp at h1

end Sub.S3313s77
