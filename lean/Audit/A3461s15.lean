import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s15

def hypercube (n : Nat) : SimpleGraph (Fin n → Bool) where
  Adj x y := ∃ i : Fin n, x i ≠ y i ∧ ∀ j : Fin n, j ≠ i → x j = y j
  symm := ⟨by
    intro x y h
    obtain ⟨i, hi, hj⟩ := h
    exact ⟨i, fun hxy => hi hxy.symm, fun j hjne => (hj j hjne).symm⟩⟩
  loopless := ⟨by
    intro x h
    obtain ⟨i, hi, -⟩ := h
    exact hi rfl⟩

noncomputable def domNumber {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Nat :=
  sInf {m | ∃ S : Finset V, (∀ v : V, v ∈ S ∨ ∃ u ∈ S, G.Adj u v) ∧ S.card = m}

def claim_1 : Prop :=
  ∀ k : Nat, 1 ≤ k →
    domNumber (hypercube (2 ^ k - 1)) = 2 ^ (2 ^ k - k - 1) ∧
    domNumber (hypercube (2 ^ k)) = 2 ^ (2 ^ k - k)

end Audit.A3461s15
