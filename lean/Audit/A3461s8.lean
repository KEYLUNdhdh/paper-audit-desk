import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s8

def hypercubeGraph (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := ∃ i, (∀ j, j ≠ i → x j = y j) ∧ x i ≠ y i
  symm := by
    refine ⟨?_⟩
    intro x y h
    obtain ⟨i, hij, hne⟩ := h
    refine ⟨i, ?_, ?_⟩
    · intro j hj
      exact (hij j hj).symm
    · intro h1
      exact hne h1.symm
  loopless := by
    refine ⟨?_⟩
    intro x h
    obtain ⟨i, _, hne⟩ := h
    exact hne rfl

noncomputable def dominationNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ ∀ v : V, v ∈ S ∨ ∃ u : V, u ∈ S ∧ G.Adj v u}

noncomputable def totalDominationNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ ∀ v : V, ∃ u : V, u ∈ S ∧ G.Adj v u}

def claim_1 : Prop :=
  ∀ n : ℕ, n ≥ 1 →
    totalDominationNumber (hypercubeGraph (n + 1)) = 2 * dominationNumber (hypercubeGraph n)

end Audit.A3461s8
