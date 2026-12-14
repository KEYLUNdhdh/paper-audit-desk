import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s11

noncomputable def indepPoly {V : Type} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  letI : DecidablePred (fun s : Finset V => ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ G.Adj u v) := fun s => Classical.dec _
  ∑ s ∈ Finset.univ.powerset.filter (fun s : Finset V => ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ G.Adj u v), lam ^ s.card

def doubleCover {V : Type} (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj p q := G.Adj p.1 q.1 ∧ p.2 ≠ q.2
  symm := by
    refine ⟨?_⟩
    intro p q h
    exact ⟨h.1.symm, fun he => h.2 he.symm⟩
  loopless := by
    refine ⟨?_⟩
    intro p h
    exact h.2 rfl

def Kdd (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) where
  Adj a b := (∃ i, a = Sum.inl i ∧ ∃ j, b = Sum.inr j) ∨ (∃ j, a = Sum.inr j ∧ ∃ i, b = Sum.inl i)
  symm := by
    refine ⟨?_⟩
    intro a b h
    rcases h with ⟨i, rfl, j, rfl⟩ | ⟨j, rfl, i, rfl⟩
    · exact Or.inr ⟨j, rfl, i, rfl⟩
    · exact Or.inl ⟨i, rfl, j, rfl⟩
  loopless := by
    refine ⟨?_⟩
    intro a h
    rcases h with ⟨i, rfl, j, hb⟩ | ⟨j, rfl, i, hb⟩
    · simp at hb
    · simp at hb

def claim_1 : Prop :=
  ∀ (N d : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = N →
    (∀ v : V, G.degree v = d) →
    ∀ lam : ℝ, 0 ≤ lam →
      indepPoly (doubleCover G) lam ≤ (indepPoly (Kdd d) lam) ^ ((N : ℝ) / (d : ℝ))

end Audit.A3613s11
