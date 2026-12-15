import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2755s4

noncomputable def IsKPlex {V : Type*} (G : SimpleGraph V) (k : ℕ) (P : Finset V) : Prop :=
  ∀ v ∈ P, {u ∈ (P : Set V) | ¬ G.Adj v u}.ncard ≤ k

def claim_1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (k l : ℕ) (P : Finset V),
    1 ≤ k → 1 ≤ l → 2 * k - 1 ≤ l →
    IsKPlex G k P → l ≤ P.card →
    ∀ u ∈ P, ∀ v ∈ P,
      (G.Adj u v → l - 2 * k ≤ {w ∈ (P : Set V) | G.Adj u w ∧ G.Adj v w}.ncard) ∧
      (¬ G.Adj u v → l - 2 * k + 2 ≤ {w ∈ (P : Set V) | G.Adj u w ∧ G.Adj v w}.ncard)

end Audit.A2755s4
