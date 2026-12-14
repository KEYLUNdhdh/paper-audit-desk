import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s6

def inn {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ i, x i * y i
def Equi {N d : ℕ} (v : Fin N → Fin d → ℝ) (a : ℝ) : Prop :=
  (∀ i, inn (v i) (v i) = 1) ∧
  (∀ i j, i ≠ j → inn (v i) (v j) = a ∨ inn (v i) (v j) = -a)
noncomputable def NA (a : ℝ) (d : ℕ) : ℕ :=
  sSup {n | ∃ v : Fin n → Fin d → ℝ, Equi v a}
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
def SpecOrd (lam : ℝ) (k : ℕ) : Prop :=
  (∃ (G : SimpleGraph (Fin k)) (_ : DecidableRel G.Adj), spec1 G = lam) ∧
  ∀ m : ℕ, m < k →
    ¬ ∃ (G : SimpleGraph (Fin m)) (_ : DecidableRel G.Adj), spec1 G = lam
def claim_1 : Prop :=
  ∀ (a : ℝ) (d k : ℕ), 0 < a → a < 1 → 0 < d →
    SpecOrd ((1 - a) / (2 * a)) k →
    d ≤ NA a d ∧
    Nat.floor ((k : ℝ) * ((d : ℝ) - 1) / ((k : ℝ) - 1)) ≤ NA a d

end Audit.A3522s6
