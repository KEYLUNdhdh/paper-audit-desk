import Mathlib

set_option autoImplicit false

namespace Audit.A2755s4

noncomputable def IsKPlex {V : Type*} (G : SimpleGraph V) (k : ℕ) (P : Set V) : Prop :=
  ∀ u ∈ P, (P \ G.neighborSet u).ncard ≤ k

noncomputable def claim_1 : Prop :=
  ∀ (k l : ℕ), 0 < k → 2 * k - 1 ≤ l →
  ∀ {V : Type*} (G : SimpleGraph V) (P : Set V),
    IsKPlex G k P → l ≤ P.ncard →
    ∀ u ∈ P, ∀ v ∈ P,
      (G.Adj u v →
        (l : ℤ) - 2 * (k : ℤ) ≤ ((G.neighborSet u ∩ G.neighborSet v ∩ P).ncard : ℤ)) ∧
      (¬ G.Adj u v →
        (l : ℤ) - 2 * (k : ℤ) + 2 ≤ ((G.neighborSet u ∩ G.neighborSet v ∩ P).ncard : ℤ))

end Audit.A2755s4
