import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2866s1

def SubgraphDegreeBound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (G.neighborFinset v ∩ S).card ≤ d

def HasDegeneracy {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  SubgraphDegreeBound G d ∧ ∀ d' : ℕ, d' < d → ¬ SubgraphDegreeBound G d'

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
    HasDegeneracy G d → (G.edgeFinset.card : ℝ) ≤ (d : ℝ) * ((n : ℝ) - ((d : ℝ) + 1) / 2)

end Audit.A2866s1
