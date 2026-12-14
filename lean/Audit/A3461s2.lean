import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s2

noncomputable def domNum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧
    ∀ v : V, ∃ u ∈ S, v = u ∨ G.Adj v u}

noncomputable def totalDomNum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧
    ∀ v : V, ∃ u ∈ S, G.Adj v u}

noncomputable def pairedDomNum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧
    (∀ v : V, ∃ u ∈ S, G.Adj v u) ∧
    ∃ f : S → S, Function.Involutive f ∧
      (∀ v : S, G.Adj v (f v)) ∧
      (∀ v : S, f v ≠ v)}

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
    (∀ v : V, ∃ u : V, G.Adj v u) →
    domNum G ≤ totalDomNum G ∧ totalDomNum G ≤ pairedDomNum G

end Audit.A3461s2
