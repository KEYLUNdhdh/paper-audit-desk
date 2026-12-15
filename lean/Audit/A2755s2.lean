import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2755s2

noncomputable def IsKPlex {V : Type*} (G : SimpleGraph V) (k : ℕ) (P : Finset V) : Prop :=
  ∀ v ∈ P, {u ∈ (P : Set V) | ¬ G.Adj v u}.ncard ≤ k

def claim_1 : Prop :=
  (∀ (V : Type) (G : SimpleGraph V) (k : ℕ) (P : Finset V),
      1 ≤ k → IsKPlex G k P → 2 * k - 1 ≤ P.card →
      (G.induce (P : Set V)).Connected ∧
      (∀ u v : ↥(P : Set V), (G.induce (P : Set V)).dist u v ≤ 2)) ∧
  (∃ (V : Type) (G : SimpleGraph V) (k : ℕ) (P : Finset V),
      1 ≤ k ∧ IsKPlex G k P ∧ P.card ≤ 2 * k - 2 ∧
      ¬ (G.induce (P : Set V)).Connected)

end Audit.A2755s2
