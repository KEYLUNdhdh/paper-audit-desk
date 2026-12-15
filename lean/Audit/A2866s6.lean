import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2866s6

def IsDegenerate {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : Nat) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, ((G.neighborSet v) ∩ (↑s : Set V)).ncard ≤ d

def HasDegeneracy {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : Nat) : Prop :=
  IsDegenerate G d ∧ ∀ d' : Nat, IsDegenerate G d' → d ≤ d'

def IsMaximalClique {V : Type} [DecidableEq V] (G : SimpleGraph V) (s : Finset V) : Prop :=
  G.IsClique (↑s : Set V) ∧ ∀ t : Finset V, G.IsClique (↑t : Set V) → s ⊆ t → t ⊆ s

noncomputable def numMaximalCliques {V : Type} [DecidableEq V] (G : SimpleGraph V) : Nat :=
  Nat.card {s : Finset V // IsMaximalClique G s}

def claim_1 : Prop :=
  ∀ d n : Nat, 3 ∣ d → d + 3 ≤ n →
    (∀ G : SimpleGraph (Fin n), HasDegeneracy G d →
      numMaximalCliques G ≤ (n - d) * 3 ^ (d / 3)) ∧
    (∃ G : SimpleGraph (Fin n), HasDegeneracy G d ∧
      numMaximalCliques G = (n - d) * 3 ^ (d / 3))

end Audit.A2866s6
