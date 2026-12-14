import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s2

def IsDomSet {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v ∉ S → ∃ u, u ∈ S ∧ G.Adj u v

def IsTotalDomSet {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ u, u ∈ S ∧ G.Adj u v

def IsPairedDomSet {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsTotalDomSet G S ∧ ∃ p : V → V, ∀ v, v ∈ S → p v ∈ S ∧ G.Adj v (p v) ∧ p (p v) = v ∧ p v ≠ v

noncomputable def gammaN {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, IsDomSet G S ∧ S.card = k}

noncomputable def gammaTN {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, IsTotalDomSet G S ∧ S.card = k}

noncomputable def gammaPrN {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, IsPairedDomSet G S ∧ S.card = k}

def claim_1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V),
    (∀ v, ∃ u, G.Adj v u) → gammaN G ≤ gammaTN G ∧ gammaTN G ≤ gammaPrN G

end Audit.A3461s2
