import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s15

open Classical

noncomputable def kddUnion (t d : ℕ) : SimpleGraph (Fin t × (Fin d ⊕ Fin d)) :=
  SimpleGraph.fromRel fun p q =>
    p.1 = q.1 ∧ ((p.2.isLeft ∧ q.2.isRight) ∨ (p.2.isRight ∧ q.2.isLeft))

noncomputable def indepFinsets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Finset (Finset V) :=
  Finset.univ.filter (fun s => ∀ v ∈ s, ∀ w ∈ s, ¬ G.Adj v w)

noncomputable def numIndep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  (indepFinsets G).card

noncomputable def indepPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ I ∈ indepFinsets G, lam ^ I.card

def claim_1 : Prop :=
  ∀ (d t : ℕ), ∀ lam : ℝ, 0 ≤ lam →
    numIndep (kddUnion t d) = (2 ^ (d + 1) - 1) ^ t ∧
    indepPoly (kddUnion t d) lam = (2 * (1 + lam) ^ d - 1) ^ t ∧
    (kddUnion t d).IsRegularOfDegree d ∧
    Fintype.card (Fin t × (Fin d ⊕ Fin d)) = 2 * d * t

end Audit.A3613s15
