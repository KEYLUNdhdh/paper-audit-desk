import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s9

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (N d : ℕ) (O E : Finset V) (lam mu : ℝ),
    Fintype.card V = N →
    (∀ v : V, G.degree v = d) →
    Disjoint O E →
    O ∪ E = Finset.univ →
    (∀ u ∈ O, ∀ v ∈ O, u ≠ v → ¬ G.Adj u v) →
    (∀ u ∈ E, ∀ v ∈ E, u ≠ v → ¬ G.Adj u v) →
    0 ≤ lam →
    0 ≤ mu →
    (∑ I ∈ Finset.univ.filter (fun I : Finset V => ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v),
      mu ^ (I ∩ O).card * lam ^ (I ∩ E).card) ≤
    Real.rpow ((1 + mu) ^ d + (1 + lam) ^ d - 1) ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s9
