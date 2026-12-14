import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s9

noncomputable def eigVals {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : V → ℝ :=
  (by
    have h : (G.adjMatrix ℝ).IsHermitian := by
      ext i j
      simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
    exact h.eigenvalues)
noncomputable def spec1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ((Finset.univ.val.map (fun i => eigVals G i)).sort (· ≥ ·)).getD 0 0
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ), 0 < r →
    (∑ i, (eigVals G i) ^ (2 * r)) ≤
      ∑ v, (spec1 (G.induce {u | G.dist v u ≤ r})) ^ (2 * r)

end Audit.A3522s9
