import Mathlib

set_option autoImplicit false

namespace Audit.A3046s8

def crossEdges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  (Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2).card

def epsCloseToTwoCliques {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (ε : ℝ) : Prop :=
  ∃ A : Finset V, A.card = n / 2 ∧ ((crossEdges G A Aᶜ : ℝ) ≤ ε * (n : ℝ) ^ 2)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (n D : ℕ) (ε : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n →
    (∀ v : V, G.degree v = D) →
    epsCloseToTwoCliques G n ε →
    (D : ℝ) ≤ (1 / 2 + 4 * ε) * (n : ℝ)

end Audit.A3046s8
