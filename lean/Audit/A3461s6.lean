import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s6

def IsDomSet {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v ∉ S → ∃ u, u ∈ S ∧ G.Adj u v

def IsTotalDomSet {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ u, u ∈ S ∧ G.Adj u v

def IsBip {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v

noncomputable def gammaN {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, IsDomSet G S ∧ S.card = k}

noncomputable def gammaTN {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, IsTotalDomSet G S ∧ S.card = k}

def claim_1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V),
    IsBip G → gammaTN (G.boxProd (⊤ : SimpleGraph (Fin 2))) = 2 * gammaN G

end Audit.A3461s6
