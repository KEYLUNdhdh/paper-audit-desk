import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s3

def IsMatchingSet {V : Type} (G : SimpleGraph V) (s : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ s, ∃ x y : V, e = Sym2.mk x y ∧ G.Adj x y) ∧
  ∀ e ∈ s, ∀ f ∈ s, e ≠ f → ∀ v : V, ¬ (v ∈ e ∧ v ∈ f)

def IsDRegular {V : Type} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ) : Prop :=
  ∀ v : V, G.degree v = d

noncomputable def matchingPoly {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ) : ℝ := by
  classical
  exact ∑ s : Finset (Sym2 V), if IsMatchingSet G s then lam ^ s.card else 0

noncomputable def edgeCount {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : Sym2 V => ∃ x y : V, e = Sym2.mk x y ∧ G.Adj x y).card

noncomputable def alphaM {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  (1 / (edgeCount G : ℝ)) * (lam * deriv (matchingPoly G) lam / matchingPoly G lam)

def unionKddGraph (m d : ℕ) : SimpleGraph (Fin m × (Fin d ⊕ Fin d)) :=
  SimpleGraph.fromRel fun x y => x.1 = y.1 ∧ (∃ a : Fin d, x.2 = Sum.inl a) ∧ ∃ b : Fin d, y.2 = Sum.inr b

def claim_1 : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite],
    IsDRegular G d → ∀ lam : ℝ, 0 < lam →
      alphaM G lam ≤ alphaM (unionKddGraph 1 d) lam ∧
      (alphaM G lam = alphaM (unionKddGraph 1 d) lam →
        ∃ m : ℕ, Nonempty (SimpleGraph.Iso (unionKddGraph m d) G))

end Audit.A3234s3
