import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3276s7

def Fam : Type := ∀ m : Nat, SimpleGraph (Fin m) → Prop

def remSet {V : Type} (G : SimpleGraph V) (S : Finset V) : Set V :=
  {v | v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj u v}

open Classical in
noncomputable def maxDeg {W : Type} [Fintype W] (H : SimpleGraph W) : Nat :=
  Finset.sup Finset.univ (fun v => Nat.card {u // H.Adj v u})

def containsSub {V : Type} (G : SimpleGraph V) (S : Finset V) (m : Nat)
    (H : SimpleGraph (Fin m)) : Prop :=
  ∃ f : Fin m → V, Function.Injective f ∧ (∀ i, f i ∈ remSet G S) ∧
    ∀ a b, H.Adj a b → G.Adj (f a) (f b)

def isolatingF {V : Type} (G : SimpleGraph V) (fam : Fam) (S : Finset V) : Prop :=
  ∀ m (H : SimpleGraph (Fin m)), fam m H → ¬ containsSub G S m H

noncomputable def iotaF {V : Type} [Fintype V] (G : SimpleGraph V) (fam : Fam) : Nat :=
  sInf {t | ∃ S : Finset V, S.card = t ∧ isolatingF G fam S}

open Classical in
noncomputable def iotaK {V : Type} [Fintype V] (G : SimpleGraph V) (k : Nat) : Nat :=
  sInf {t | ∃ S : Finset V, S.card = t ∧ maxDeg (G.induce (remSet G S)) ≤ k}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n k : Nat),
    Fintype.card V = n →
    ∀ fam : Fam, (∀ m (H : SimpleGraph (Fin m)), fam m H → k + 1 ≤ maxDeg H) →
      iotaF G fam ≤ iotaK G k

end Audit.A3276s7
