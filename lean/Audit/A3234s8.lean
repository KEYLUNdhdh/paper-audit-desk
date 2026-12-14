import Mathlib

set_option autoImplicit false

namespace Audit.A3234s8

open Classical
noncomputable def Ppoly {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ I ∈ Finset.univ.filter (fun I : Finset V => ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b), lam ^ I.card
noncomputable def ProbIndepSup {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ) (S : Finset V) : ℝ :=
  (∑ I ∈ Finset.univ.filter (fun I : Finset V => ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b),
    if S ⊆ I then lam ^ I.card else 0) / Ppoly G lam
noncomputable def ProbUncovSup {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ) (S : Finset V) : ℝ :=
  (∑ I ∈ Finset.univ.filter (fun I : Finset V => ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b),
    if ∀ u ∈ S, ∀ w ∈ I, ¬ G.Adj u w then lam ^ I.card else 0) / Ppoly G lam
def claim_1 : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) (c : Fin n → Bool),
    (∀ ⦃u v : Fin n⦄, G.Adj u v → c u ≠ c v) → 2 ≤ r →
    ∀ (u : Fin r → Fin n), (∀ i : Fin r, c (u i) = true) →
    ∀ lam : ℝ,
      (∏ i : Fin r, ProbIndepSup G lam {u i}) ≤
        ProbIndepSup G lam (Finset.univ.image u) ∧
      (∏ i : Fin r, ProbUncovSup G lam {u i}) ≤
        ProbUncovSup G lam (Finset.univ.image u) ∧
      (0 < lam ∧ ∃ i j : Fin r, i ≠ j ∧ G.Reachable (u i) (u j) →
        (∏ i : Fin r, ProbIndepSup G lam {u i}) <
          ProbIndepSup G lam (Finset.univ.image u) ∧
        (∏ i : Fin r, ProbUncovSup G lam {u i}) <
          ProbUncovSup G lam (Finset.univ.image u))

end Audit.A3234s8
