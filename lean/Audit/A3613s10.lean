import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s10

noncomputable def independencePolynomial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  by
    classical
    exact ∑ I ∈ Finset.univ.filter
      (fun I : Finset V => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v), lam ^ I.card

def claim_1 : Prop :=
  ∀ (N d : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℝ),
    Fintype.card V = N →
    (∀ v : V, (G.neighborSet v).ncard = d) →
    G.Colorable 2 →
    0 ≤ lam →
    independencePolynomial G lam ≤
      (2 * (1 + lam) ^ d - 1) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s10
