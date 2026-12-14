import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s4

noncomputable def eigVals {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : V → ℝ :=
  (by
    have h : (G.adjMatrix ℝ).IsHermitian := by
      ext i j
      simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
    exact h.eigenvalues)
noncomputable def sortedEigs {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : List ℝ :=
  (Finset.univ.val.map (fun i => eigVals G i)).sort (· ≥ ·)
noncomputable def kthEig {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) : ℝ :=
  (sortedEigs G).getD (j - 1) 0
noncomputable def eigMult {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => eigVals G i = kthEig G j)).card
def claim_1 : Prop :=
  ∀ (j Δ : ℕ), ∃ C : ℝ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (n : ℕ),
      Fintype.card V = n →
      G.Preconnected → Nonempty V →
      (∀ v, G.degree v ≤ Δ) →
      (eigMult G j : ℝ) ≤ C * (n : ℝ) / Real.log (Real.log (n : ℝ))

end Audit.A3522s4
