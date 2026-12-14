import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s12

def IsIndepSet {V : Type} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b

noncomputable def IndepPoly {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ) : ℝ := by
  classical
  exact ∑ I : Finset V, if IsIndepSet G I then lam ^ I.card else 0

def Kdd (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) where
  Adj a b := (∃ i j, a = Sum.inl i ∧ b = Sum.inr j) ∨ (∃ i j, a = Sum.inr i ∧ b = Sum.inl j)
  symm := by
    refine ⟨?_⟩
    intro a b h
    rcases h with ⟨i, j, ha, hb⟩ | ⟨i, j, ha, hb⟩
    · exact Or.inr ⟨j, i, hb, ha⟩
    · exact Or.inl ⟨j, i, hb, ha⟩
  loopless := by
    refine ⟨?_⟩
    intro a h
    rcases h with ⟨i, j, ha, hb⟩ | ⟨i, j, ha, hb⟩ <;> simp_all

def claim_1 : Prop :=
  ∀ (N d : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    Fintype.card V = N →
    (∀ v : V, Nat.card (G.neighborSet v) = d) →
    ∀ lam : ℝ, 0 ≤ lam →
      IndepPoly G lam ≤ (IndepPoly (Kdd d) lam) ^ ((N : ℝ) / (2 * (d : ℝ))) ∧
      (IndepPoly (Kdd d) lam) ^ ((N : ℝ) / (2 * (d : ℝ))) =
        (2 * (1 + lam) ^ d - 1) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s12
