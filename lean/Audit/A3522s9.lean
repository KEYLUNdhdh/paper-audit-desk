import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s9

noncomputable def adjHerm {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    (H.adjMatrix ℝ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, star_one, star_zero]
  by_cases h : H.Adj i j
  · simp [h, h.symm]
  · have h2 : ¬ H.Adj j i := fun hh => h hh.symm
    simp [h, h2]

noncomputable def adjEig {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] : W → ℝ :=
  (adjHerm H).eigenvalues

noncomputable def specRad {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] : ℝ :=
  ((Finset.univ.image (adjEig H)).max).getD 0

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ), 0 < r →
    (∑ i : V, (adjEig G i) ^ (2 * r)) ≤
      ∑ v : V, (specRad (G.induce {u | G.edist v u ≤ (r : ℕ∞)})) ^ (2 * r)

end Audit.A3522s9
