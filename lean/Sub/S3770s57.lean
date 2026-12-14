import Mathlib
import Audit.A3770
import Audit.A3770s57

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3770s57

theorem solution : Audit.A3770.claim_57 ↔ Audit.A3770s57.claim_1 := by
  constructor
  · intro h57
    exfalso
    have hiff := h57 3 2 (by norm_num) (by norm_num) (0 : ℝ)
    have hL : ((SimpleGraph.turanGraph 3 2).adjMatrix ℝ).charpoly.eval (0 : ℝ) = 0 := by
      have hmat : (SimpleGraph.turanGraph 3 2).adjMatrix ℝ
          = !![(0 : ℝ), 1, 0; 1, 0, 1; 0, 1, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [SimpleGraph.adjMatrix, SimpleGraph.turanGraph, Matrix.of_apply] <;>
          decide
      rw [hmat]
      simp [Matrix.charpoly, Matrix.det_fin_three]
    have hR : ¬ ((0 : ℝ) ^ 2 = Audit.A3770.clSum (SimpleGraph.turanGraph 3 2) 2 (0 : ℝ)) := by
      have hcl : (SimpleGraph.turanGraph 3 2).cliqueFinset 2
          = { {⟨0, by norm_num⟩, ⟨1, by norm_num⟩},
              {⟨1, by norm_num⟩, ⟨2, by norm_num⟩} } := by
        decide
      have hkc : Audit.A3770.kc (SimpleGraph.turanGraph 3 2) 2 = 2 := by
        unfold Audit.A3770.kc
        rw [hcl]
        decide
      have hsum : Audit.A3770.clSum (SimpleGraph.turanGraph 3 2) 2 (0 : ℝ) = 2 := by
        unfold Audit.A3770.clSum
        rw [show Finset.Icc 2 2 = {2} from rfl]
        rw [Finset.sum_singleton]
        rw [hkc]
        norm_num
      rw [hsum]
      norm_num
    exact hR (hiff.mp hL)
  · intro h1
    exfalso
    obtain ⟨_, hx, _⟩ := h1 0 1 (fun _ _ _ => 0) (0 : ℝ) (1 : ℝ) (-1 : ℝ)
      (by simp)
      (by
        intro y hy
        have hy0 : y = 0 := by
          simpa using hy
        rw [hy0])
      (by norm_num)
    norm_num at hx

end Sub.S3770s57
