import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3276s2

structure GraphRep where
  vert : Type
  graph : SimpleGraph vert

def closedNbhd {V : Type} (G : SimpleGraph V) (S : Set V) : Set V :=
  S ∪ ⋃ v ∈ S, G.neighborSet v

def domSet {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v, v ∉ S → ∃ u ∈ S, G.Adj v u

def isolatingSet {V : Type} (G : SimpleGraph V) (Fam : Set GraphRep) (S : Set V) : Prop :=
  ∀ H ∈ Fam, ¬ ∃ f : H.vert → ↥((closedNbhd G S)ᶜ),
    Function.Injective f ∧ ∀ a b, H.graph.Adj a b → G.Adj (f a).1 (f b).1

noncomputable def gammaNumber {V : Type} (G : SimpleGraph V) : Nat :=
  sInf {k : Nat | ∃ S : Set V, domSet G S ∧ Nat.card ↥S = k}

noncomputable def iotaNumber {V : Type} (G : SimpleGraph V) (Fam : Set GraphRep) : Nat :=
  sInf {k : Nat | ∃ S : Set V, isolatingSet G Fam S ∧ Nat.card ↥S = k}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (n : Nat),
    Fintype.card V = n → ∀ Fam : Set GraphRep, iotaNumber G Fam ≤ gammaNumber G

end Audit.A3276s2
