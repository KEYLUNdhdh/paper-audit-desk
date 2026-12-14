import Mathlib
import Audit.A3264
import Audit.A3264s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3264s1

theorem solution : Audit.A3264.claim_1 ↔ Audit.A3264s1.claim_1 := by
  have hL : ¬ Audit.A3264.claim_1 := by
    intro h
    obtain ⟨C, hCpos, hC⟩ := h 1 (by norm_num) (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    obtain ⟨-, h2⟩ := hC 0
    have hge : (1 : ℝ) ≤ Audit.A3264.opHeight (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0 := by
      unfold Audit.A3264.opHeight
      exact le_max_left _ _
    simp [Audit.A3264.printedClassicalHeight] at h2
    linarith
  constructor
  · intro h
    exact (hL h).elim
  · intro h
    obtain ⟨C, hCpos, hC⟩ := h (ULift ℚ) ⊤
      (fun φ => (2 : ℝ) * (((φ ⟨⟨1⟩, Submodule.mem_top⟩).1.down : ℝ)))
      (fun φ => (((φ ⟨⟨1⟩, Submodule.mem_top⟩).1.down : ℝ)))
      (by
        intro φ hφ
        linarith)
      (by
        refine ⟨2, 2, by norm_num, by norm_num, fun φ => ?_⟩
        exact ⟨le_refl _, le_refl _⟩)
    have hp := hC LinearMap.id
    have hn := hC (-LinearMap.id)
    simp at hp hn
    have hm := mul_le_mul hp.2 hn.1 (by norm_num) (le_of_lt hCpos)
    rw [mul_inv_cancel₀ (ne_of_gt hCpos)] at hm
    norm_num at hm

end Sub.S3264s1
