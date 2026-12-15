import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3276s7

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

def kIndependentRemainder {V : Type} (G : SimpleGraph V) (R : Set V) (k : ℕ) : Prop :=
  ∀ v : V, v ∈ R → Nat.card {u // u ∈ R ∧ G.Adj v u} ≤ k

def kIsolating {V : Type} (G : SimpleGraph V) (k : ℕ) (S : Finset V) : Prop :=
  kIndependentRemainder G (remainderSet G S) k

noncomputable def iotaKFun {V : Type} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m | ∃ S : Finset V, kIsolating G k S ∧ S.card = m}

noncomputable def maxDegFun {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup fun v => Nat.card {u // G.Adj v u}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (n : ℕ),
    Fintype.card V = n →
    ∀ (Fam : Set (SimpleGraph V)) (k : ℕ), 0 ≤ k →
      (∀ F ∈ Fam, k + 1 ≤ maxDegFun F) →
      iotaFun G Fam ≤ iotaKFun G k

end Audit.A3276s7
