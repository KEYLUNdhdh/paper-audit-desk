import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s7

def prismGraph {V : Type} (G : SimpleGraph V) : SimpleGraph (V × Bool) :=
  SimpleGraph.fromRel fun p q => (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1)

def IsTotalDom {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, ∃ u ∈ S, G.Adj v u

def HasPerfectMatchingOn {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ f : V → V, ∀ x ∈ S, f x ∈ S ∧ G.Adj x (f x) ∧ x ≠ f x ∧ f (f x) = x

def IsPairedDom {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsTotalDom G S ∧ HasPerfectMatchingOn G S

def IsTotalRestrainedDom {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsTotalDom G S ∧ ∀ v : V, v ∉ S → ∃ u : V, u ∉ S ∧ G.Adj v u

noncomputable def totalDomNum {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, IsTotalDom G S ∧ S.card = n}

noncomputable def pairedDomNum {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, IsPairedDom G S ∧ S.card = n}

noncomputable def totalRestrainedDomNum {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, IsTotalRestrainedDom G S ∧ S.card = n}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Colorable 2 →
      totalDomNum (prismGraph G) = pairedDomNum (prismGraph G) ∧
        pairedDomNum (prismGraph G) = totalRestrainedDomNum (prismGraph G)

end Audit.A3461s7
