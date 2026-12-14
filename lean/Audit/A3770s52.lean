import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3770s52

noncomputable def degreeNat {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (G.neighborSet v).ncard

noncomputable def maxDegreeNat {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup fun v => degreeNat G v

def IsStronglyRegularGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ d a b : ℕ,
    (∀ v : Fin n, degreeNat G v = d) ∧
    ∀ u v : Fin n, u ≠ v →
      (G.Adj u v → (G.commonNeighbors u v).ncard = a) ∧
      (¬ G.Adj u v → (G.commonNeighbors u v).ncard = b)

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected →
    IsStronglyRegularGraph G →
    ∃ k l : ℕ,
      k ≤ l ∧
      ((maxDegreeNat G : ℤ) ^ 2 -
        (maxDegreeNat G : ℤ) * ((k : ℤ) - (l : ℤ) + 1) >
        (l : ℤ) * ((n : ℤ) - 1)) ∧
      ∀ u v : Fin n, u ≠ v →
        (G.Adj u v → (G.commonNeighbors u v).ncard = k) ∧
        (¬ G.Adj u v → (G.commonNeighbors u v).ncard = l)

end Audit.A3770s52
