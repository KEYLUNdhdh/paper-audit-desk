import Mathlib

set_option autoImplicit false

namespace Audit.A3046s5

noncomputable def crossN {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : V × V => p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2)).card
noncomputable def insideCompOrderedN {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).card
noncomputable def insideCompQ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V) : ℚ :=
  (insideCompOrderedN G A : ℚ) / 2
noncomputable def degN {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun u : V => G.Adj v u)).card
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n D : ℕ) (A' B' : Finset V),
    Fintype.card V = n →
    Disjoint A' B' →
    A' ∪ B' = Finset.univ →
    (∀ v : V, degN G v = D) →
    (Odd (crossN G A' B') ↔ (Odd A'.card ∧ Odd D)) ∧
    ((crossN G A' B' : ℚ) = insideCompQ G A' + insideCompQ G B' +
      ((2 * (D : ℚ) + 2 - (n : ℚ)) * (n : ℚ)) / 4 -
      (((A'.card : ℚ) - (B'.card : ℚ)) ^ 2) / 4)

end Audit.A3046s5
