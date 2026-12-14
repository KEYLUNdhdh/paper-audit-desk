import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s1

noncomputable def domNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Set V, S.Finite ∧
    (∀ v : V, v ∉ S → ∃ u ∈ S, G.Adj u v) ∧ S.ncard = n}

noncomputable def totalDomNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Set V, S.Finite ∧
    (∀ v : V, ∃ u ∈ S, G.Adj u v) ∧ S.ncard = n}

noncomputable def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ (V : Type) (G : SimpleGraph V),
      G.Connected ∧
        (totalDomNum (G.boxProd (⊤ : SimpleGraph Bool)) : ℤ)
          - 2 * (domNum G : ℤ) = (k : ℤ)

end Audit.A3461s1
