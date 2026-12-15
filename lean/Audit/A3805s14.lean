import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s14

noncomputable def indepPoly {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℝ) : ℝ := by
  classical
  exact ∑ I ∈ Finset.univ.powerset.filter
    (fun I => ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v), lam ^ I.card
noncomputable def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V) (Δ : ℕ) (e f : V → ℕ) (lam : ℝ),
    G.Connected →
    (∀ v : V, G.degree v ≤ Δ) →
    G.degree w = Δ →
    0 < lam →
    (∀ v : V, e v =
      ((G.neighborFinset v).filter (fun u => G.Adj w u)).card) →
    (∀ v : V, f v =
      ((G.neighborFinset v).filter (fun u => u ≠ w ∧ ¬ G.Adj w u)).card) →
    (∀ v : V, G.dist w v = 2 → e v + f v = G.degree v) →
    lam * indepPoly
        (G.induce (((Finset.univ.filter
          (fun v => v ≠ w ∧ ¬ G.Adj w v)) : Finset V) : Set V)) lam =
      lam *
        (∏ v ∈ Finset.univ.filter (fun v => G.dist w v = 2),
          (((f v : ℝ) + 1) * lam + 1) ^ ((1 : ℝ) / ((f v : ℝ) + 1))) *
        (∏ v ∈ Finset.univ.filter (fun v => 3 ≤ G.dist w v),
          (((G.degree v : ℝ) + 1) * lam + 1) ^
            ((1 : ℝ) / ((G.degree v : ℝ) + 1)))

end Audit.A3805s14
