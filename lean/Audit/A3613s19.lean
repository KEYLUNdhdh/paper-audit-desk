import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s19

def iCard (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter (fun S : Finset V => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)).card
def claim_1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (N d : ℕ), Fintype.card V = N → (∀ v, G.degree v = d) →
      (iCard V G : ℝ) ≤
        (2 : ℝ) ^ ((N : ℝ) / 2 * (1 + 1 / (d : ℝ) +
          (C / (d : ℝ)) * Real.sqrt (Real.log (d : ℝ) / (d : ℝ))))

end Audit.A3613s19
