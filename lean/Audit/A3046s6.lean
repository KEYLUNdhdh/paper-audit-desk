import Mathlib

set_option autoImplicit false

namespace Audit.A3046s6

noncomputable def crossCard {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B U : Finset V) : ℕ := by
  classical
  exact (((A \ U) ×ˢ (B \ U)).filter fun p => G.Adj p.1 p.2).card
noncomputable def degIn {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) (S : Finset V) : ℕ := by
  classical
  exact (Finset.univ.filter fun u => G.Adj v u ∧ u ∈ S).card
def claim_1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (n D : ℕ) (G : SimpleGraph V) (A' B' : Finset V), Fintype.card V = n → n / 2 ≤ D → (∀ v : V, degIn G v Finset.univ = D) → Disjoint A' B' → A' ∪ B' = Finset.univ → (D : ℚ) / 2 ≤ (A'.card : ℚ) → (D : ℚ) / 2 ≤ (B'.card : ℚ) → (∀ v : V, v ∈ A' → (degIn G v B' : ℚ) ≤ (D : ℚ) / 2) → (∀ v : V, v ∈ B' → (degIn G v A' : ℚ) ≤ (D : ℚ) / 2) → ∀ U : Finset V, U.card ≤ 3 → ((n : ℚ) / 2 ≤ (D : ℚ) → (D : ℚ) - 28 ≤ (crossCard G A' B' U : ℚ)) ∧ ((D : ℚ) = ((n : ℚ) - 1) / 2 → (D : ℚ) / 2 - 28 ≤ (crossCard G A' B' U : ℚ))

end Audit.A3046s6
