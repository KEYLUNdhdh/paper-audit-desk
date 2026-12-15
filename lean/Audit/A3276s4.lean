import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3276s4

def closedNeighborhood {V : Type} (G : SimpleGraph V) (S : Set V) : Set V :=
  S ∪ {u | ∃ v ∈ S, G.Adj u v}

def IsIsolating {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u ∉ closedNeighborhood G S, ∀ v ∉ closedNeighborhood G S, ¬ G.Adj u v

noncomputable def iotaVal {V : Type} (G : SimpleGraph V) : Nat :=
  sInf {k | ∃ S : Set V, S.Finite ∧ IsIsolating G S ∧ Nat.card S = k}

def claim_1 : Prop :=
  ∀ (n : Nat) (V : Type) [Fintype V], Fintype.card V = n →
    ∀ G : SimpleGraph V, iotaVal G = 0 ↔ G = (⊤ : SimpleGraph V)ᶜ

end Audit.A3276s4
