import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s2

noncomputable def indPred {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v
noncomputable def indPoly {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  letI : DecidablePred (fun I : Finset V => indPred G I) := Classical.decPred _
  ∑ I ∈ Finset.univ.filter (fun I : Finset V => indPred G I), lam ^ I.card
noncomputable def alphaG {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ((Fintype.card V : ℝ)⁻¹) * (lam * deriv (fun x : ℝ => indPoly G x) lam / indPoly G lam)
noncomputable def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (d : ℕ) (lam aT : ℝ),
    0 < lam →
    (∀ v : V, Nat.card (G.neighborSet v) = d) →
    (∀ u v : V, ∃ e : V ≃ V, ∀ a b : V, G.Adj a b ↔ G.Adj (e a) (e b)) →
    (∃ c : V → Bool, ∀ a b : V, G.Adj a b → c a ≠ c b) →
    aT / (lam * (1 - aT)) = ((1 - 2 * aT) / (1 - aT)) ^ d →
    alphaG G lam > aT

end Audit.A3234s2
