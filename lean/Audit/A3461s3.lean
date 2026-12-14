import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s3

def IsolateFree (V : Type*) [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ u, G.Adj v u

def IsTotalDominating (V : Type*) [Fintype V] (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v : V, ∃ u ∈ S, G.Adj v u

def IsTotalRestrainedDominating (V : Type*) [Fintype V] (G : SimpleGraph V) (S : Set V) : Prop :=
  IsTotalDominating V G S ∧ ∀ v ∉ S, ∃ u ∉ S, G.Adj v u

noncomputable def totalDominationNumber (V : Type*) [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧ IsTotalDominating V G (S : Set V)}

noncomputable def totalRestrainedDominationNumber (V : Type*) [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧ IsTotalRestrainedDominating V G (S : Set V)}

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
    IsolateFree V G →
    totalDominationNumber V G ≤ totalRestrainedDominationNumber V G

end Audit.A3461s3
