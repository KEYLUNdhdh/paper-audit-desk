import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3276s2

def FamGraph := Σ m : Nat, SimpleGraph (Fin m)

def IsFIsolating {V : Type} [DecidableEq V] (G : SimpleGraph V) (Fam : Set FamGraph) (S : Finset V) : Prop :=
  ∀ F ∈ Fam, ¬ ∃ f : Fin F.1 → V, Function.Injective f ∧ (∀ a, f a ∉ S ∧ ∀ u ∈ S, ¬ G.Adj u (f a)) ∧ ∀ a b, F.2.Adj a b → G.Adj (f a) (f b)

def IsDominating {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, v ∉ S → ∃ u ∈ S, G.Adj u v

noncomputable def iotaVal {V : Type} [DecidableEq V] (G : SimpleGraph V) (Fam : Set FamGraph) : Nat :=
  sInf {m : Nat | ∃ S : Finset V, IsFIsolating G Fam S ∧ S.card = m}

noncomputable def gammaVal {V : Type} [DecidableEq V] (G : SimpleGraph V) : Nat :=
  sInf {m : Nat | ∃ S : Finset V, IsDominating G S ∧ S.card = m}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : Nat) (Fam : Set FamGraph),
    Fintype.card V = n → iotaVal G Fam ≤ gammaVal G

end Audit.A3276s2
