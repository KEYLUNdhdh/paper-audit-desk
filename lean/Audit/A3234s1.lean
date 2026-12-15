import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s1

noncomputable def indepPoly (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ I : Finset V, @ite ℝ (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v) (Classical.propDecidable _) (lam ^ I.card) 0

noncomputable def occupancy (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * (lam * deriv (indepPoly V G) lam / indepPoly V G lam)

def crossRel (d : ℕ) (x y : Fin d ⊕ Fin d) : Prop :=
  ∃ i j, x = Sum.inl i ∧ y = Sum.inr j

def KddGraph (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) :=
  SimpleGraph.fromRel (crossRel d)

def unionCopiesKdd (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ (ι : Type) (_inst : Fintype ι) (_inst2 : Nonempty ι) (e : V ≃ ι × (Fin d ⊕ Fin d)),
    ∀ a b : V, G.Adj a b ↔ (e a).1 = (e b).1 ∧ (KddGraph d).Adj (e a).2 (e b).2

def claim_1 : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 0 < lam →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ v : V, ∃ s : Finset V, (∀ u : V, u ∈ s ↔ G.Adj v u) ∧ s.card = d) →
      occupancy V G lam ≤ occupancy (Fin d ⊕ Fin d) (KddGraph d) lam ∧
      occupancy (Fin d ⊕ Fin d) (KddGraph d) lam =
        lam * (1 + lam) ^ (d - 1) / (2 * (1 + lam) ^ d - 1) ∧
      (occupancy V G lam =
        occupancy (Fin d ⊕ Fin d) (KddGraph d) lam →
        unionCopiesKdd V G d)

end Audit.A3234s1
