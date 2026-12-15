import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3276s1

noncomputable def closedNbrSet {V : Type} (G : SimpleGraph V) (S : Finset V) : Set V :=
  {x | x ∈ S ∨ ∃ y ∈ S, G.Adj y x}

noncomputable def remainderSet {V : Type} (G : SimpleGraph V) (S : Finset V) : Set V :=
  Set.univ \ closedNbrSet G S

def containsMember {V : Type} (G : SimpleGraph V) (R : Set V)
    (Fam : Set (SimpleGraph V)) : Prop :=
  ∃ H ∈ Fam, ∃ f : V → V, Function.Injective f ∧
    (∀ a b : V, H.Adj a b → G.Adj (f a) (f b)) ∧ ∀ a : V, f a ∈ R

def fIsolating {V : Type} (G : SimpleGraph V) (Fam : Set (SimpleGraph V))
    (S : Finset V) : Prop :=
  ¬ containsMember G (remainderSet G S) Fam

noncomputable def iotaFun {V : Type} (G : SimpleGraph V) (Fam : Set (SimpleGraph V)) : ℕ :=
  sInf {m | ∃ S : Finset V, fIsolating G Fam S ∧ S.card = m}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (n : ℕ),
    Fintype.card V = n →
    ∀ (Fam Fam' : Set (SimpleGraph V)), Fam' ⊆ Fam →
      iotaFun G Fam' ≤ iotaFun G Fam

end Audit.A3276s1
