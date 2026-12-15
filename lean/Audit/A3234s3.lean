import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s3

noncomputable def matchingSum {V : Type} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ := by
  classical
  exact ∑ S ∈ Finset.univ.filter (fun S : Finset (Sym2 V) =>
    (∀ e ∈ S, e ∈ G.edgeSet) ∧
    ∀ e ∈ S, ∀ f ∈ S, e ≠ f → ∀ a b c d : V,
      e = s(a, b) → f = s(c, d) → a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d),
    lam ^ S.card

noncomputable def weightedMatchingSum {V : Type} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ := by
  classical
  exact ∑ S ∈ Finset.univ.filter (fun S : Finset (Sym2 V) =>
    (∀ e ∈ S, e ∈ G.edgeSet) ∧
    ∀ e ∈ S, ∀ f ∈ S, e ≠ f → ∀ a b c d : V,
      e = s(a, b) → f = s(c, d) → a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d),
    (S.card : ℝ) * lam ^ S.card

noncomputable def edgeCountOf {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : Sym2 V => e ∈ G.edgeSet)).card

noncomputable def edgeOccupancy {V : Type} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  (1 / (edgeCountOf G : ℝ)) * (weightedMatchingSum G lam / matchingSum G lam)

def Kdd (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) :=
  SimpleGraph.fromRel (fun a b => ∃ x y : Fin d, a = Sum.inl x ∧ b = Sum.inr y)

def claim_1 : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ v, Nat.card ↥(G.neighborSet v) = d) →
    ∀ lam : ℝ, 0 < lam →
      edgeOccupancy G lam ≤ edgeOccupancy (Kdd d) lam ∧
      (edgeOccupancy G lam = edgeOccupancy (Kdd d) lam →
        ∃ (ι : Type) (_ : Fintype ι) (e : V ≃ ι × (Fin d ⊕ Fin d)),
          ∀ a b, G.Adj a b ↔
            (e a).1 = (e b).1 ∧ (Kdd d).Adj (e a).2 (e b).2)

end Audit.A3234s3
