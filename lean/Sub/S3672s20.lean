import Mathlib
import Audit.A3672
import Audit.A3672s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3672s20

theorem solution : Audit.A3672.claim_20 ↔ Audit.A3672s20.claim_1 := by
  constructor
  · intro h
    exfalso
    have h2 := h 2 0 1 (by decide) 1 (le_refl 1)
    have hcard : Fintype.card (Audit.A3672.Toss 2) = 2 := by decide
    have huniv : (Finset.univ : Finset (Audit.A3672.Toss 2))
        = {(fun _ => true), (fun _ => false)} := by decide
    have h01 : (0 : Fin 2) < 1 := by decide
    have e1 : Audit.A3672.adjT (fun _ => true) (0 : Fin 2) 1 = 1 := by
      simp [Audit.A3672.adjT, Audit.A3672.adjacency, SimpleGraph.adjMatrix,
        Audit.A3672.graphOf, Audit.A3672.linked, h01]
    have e0 : Audit.A3672.adjT (fun _ => false) (0 : Fin 2) 1 = 0 := by
      simp [Audit.A3672.adjT, Audit.A3672.adjacency, SimpleGraph.adjMatrix,
        Audit.A3672.graphOf, Audit.A3672.linked, h01]
    have hsum : ∑ w : Audit.A3672.Toss 2,
        Audit.A3672.adjT w 0 1 ^ (2 * 1) = 1 := by
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton, e1, e0]
      norm_num
    rw [Audit.A3672.tossMean, hsum, hcard] at h2
    norm_num at h2
  · intro h
    exfalso
    have h2 := h 2 1 2 1 (le_refl 1) (by norm_num) (by norm_num) (le_refl 1)
    norm_num at h2

end Sub.S3672s20
