import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s8

def IsDominatingSet {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, v ∈ S ∨ ∃ u ∈ S, G.Adj u v

def IsTotalDominatingSet {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, ∃ u ∈ S, G.Adj u v

noncomputable def dominationNumber {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Nat :=
  sInf {k : Nat | ∃ S : Finset V, IsDominatingSet G S ∧ S.card = k}

noncomputable def totalDominationNumber {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Nat :=
  sInf {k : Nat | ∃ S : Finset V, IsTotalDominatingSet G S ∧ S.card = k}

def hypercubeGraph (n : Nat) : SimpleGraph (Fin n → Bool) where
  Adj u v := ∃ i : Fin n, (∀ j : Fin n, j ≠ i → u j = v j) ∧ u i ≠ v i
  symm := by
    constructor
    rintro u v ⟨i, h1, h2⟩
    exact ⟨i, fun j hj => (h1 j hj).symm, fun hne => h2 hne.symm⟩
  loopless := by
    constructor
    rintro v ⟨i, h1, h2⟩
    exact h2 rfl

def claim_1 : Prop :=
  ∀ n : Nat, n ≥ 1 → totalDominationNumber (hypercubeGraph (n + 1)) = 2 * dominationNumber (hypercubeGraph n)

end Audit.A3461s8
