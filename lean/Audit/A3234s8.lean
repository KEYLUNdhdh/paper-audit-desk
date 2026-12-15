import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s8

noncomputable def indPred {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v
noncomputable def indPoly {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  letI : DecidablePred (fun I : Finset V => indPred G I) := Classical.decPred _
  ∑ I ∈ Finset.univ.filter (fun I : Finset V => indPred G I), lam ^ I.card
noncomputable def probSubset {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) (S : Set V) : ℝ :=
  letI : DecidablePred (fun I : Finset V => indPred G I ∧ ∀ x ∈ S, x ∈ I) := Classical.decPred _
  (∑ I ∈ Finset.univ.filter (fun I : Finset V => indPred G I ∧ ∀ x ∈ S, x ∈ I), lam ^ I.card) / indPoly G lam
noncomputable def probUncoveredSubset {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) (S : Set V) : ℝ :=
  letI : DecidablePred (fun I : Finset V => indPred G I ∧ ∀ x ∈ S, ∀ w ∈ I, ¬ G.Adj x w) := Classical.decPred _
  (∑ I ∈ Finset.univ.filter (fun I : Finset V => indPred G I ∧ ∀ x ∈ S, ∀ w ∈ I, ¬ G.Adj x w), lam ^ I.card) / indPoly G lam
noncomputable def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (E O : Set V) (r : ℕ) (u : Fin r → V) (lam : ℝ),
    2 ≤ r →
    (∀ x : V, (x ∈ E ∧ x ∉ O) ∨ (x ∈ O ∧ x ∉ E)) →
    (∀ a b : V, G.Adj a b → ((a ∈ E ∧ b ∈ O) ∨ (a ∈ O ∧ b ∈ E))) →
    (∀ i : Fin r, u i ∈ E) →
    (∏ i : Fin r, probSubset G lam {u i} ≤ probSubset G lam (Set.range u)) ∧
    (∏ i : Fin r, probUncoveredSubset G lam {u i} ≤ probUncoveredSubset G lam (Set.range u)) ∧
    ((0 < lam ∧ ∃ i j : Fin r, i ≠ j ∧ G.Reachable (u i) (u j)) →
      (∏ i : Fin r, probSubset G lam {u i} < probSubset G lam (Set.range u)) ∧
      (∏ i : Fin r, probUncoveredSubset G lam {u i} < probUncoveredSubset G lam (Set.range u)))

end Audit.A3234s8
