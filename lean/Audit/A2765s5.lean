import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2765s5

def HasHamiltonianPath {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ u v : V, ∃ p : G.Walk u v, p.length + 1 = Fintype.card V ∧ p.support.Nodup

def HasHamiltonianCycle {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ u : V, ∃ p : G.Walk u u, p.length = Fintype.card V ∧ p.support.dropLast.Nodup

def IsCompletePlusIsolated {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ x : V, (∀ y : V, ¬ G.Adj x y) ∧
    ∀ y z : V, y ≠ x → z ≠ x → y ≠ z → G.Adj y z

def IsCompleteWithPendantEdge {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ x a : V, x ≠ a ∧ G.Adj a x ∧ (∀ y : V, G.Adj x y → y = a) ∧
    ∀ y z : V, y ≠ x → z ≠ x → y ≠ z → G.Adj y z

def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
    (Nat.choose (n - 1) 2 ≤ G.edgeSet.ncard →
      HasHamiltonianPath G ∨ IsCompletePlusIsolated G) ∧
    (Nat.choose (n - 1) 2 < G.edgeSet.ncard →
      HasHamiltonianCycle G ∨ IsCompleteWithPendantEdge G)

end Audit.A2765s5
