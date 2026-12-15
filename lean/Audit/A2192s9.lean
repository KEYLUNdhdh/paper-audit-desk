import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2192s9

def isSymmetricMatrixRadius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) : Prop :=
  IsGreatest {s : ℝ | ∃ t : ℝ, ∃ x : Fin n → ℝ,
    x ≠ 0 ∧ M.mulVec x = t • x ∧ s = |t|} r

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (α : ℝ),
    0 < n → 0 ≤ α → α ≤ 1 →
      let A := G.adjMatrix ℝ
      let D := Matrix.diagonal (fun v : Fin n => (G.degree v : ℝ))
      let B := α • D + (1 - α) • A
      let Δ := G.maxDegree
      ∃ r s : ℝ, isSymmetricMatrixRadius A r ∧ isSymmetricMatrixRadius B s ∧
        r ≤ s ∧ s ≤ (Δ : ℝ) ∧
        (s = (Δ : ℝ) → α = 1 ∨ G.IsRegularOfDegree Δ)

end Audit.A2192s9
