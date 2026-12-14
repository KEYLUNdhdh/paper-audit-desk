import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3081s33

def KG {α : Type} [DecidableEq α] (M : Finset α) (s : ℕ) :
    SimpleGraph {A : Finset α // A ⊆ M ∧ A.card = s} where
  Adj A B := ((A.1 ∪ B.1) \ (A.1 ∩ B.1)).card = 2
  symm := ⟨fun {A B} h => by
    rw [Finset.union_comm, Finset.inter_comm]
    exact h⟩
  loopless := ⟨fun A h => by simp at h⟩

def claim_1 : Prop :=
  ∀ {α : Type} [DecidableEq α] (M : Finset α) (s : ℕ), s ≤ M.card →
    (KG M s).Connected ∧
    ∃ (N : ℕ) (f : Fin N → {A : Finset α // A ⊆ M ∧ A.card = s}),
      Function.Bijective f ∧
      ∀ (i : Fin N) (h : i.val + 1 < N),
        (KG M s).Adj (f i) (f ⟨i.val + 1, h⟩)

end Audit.A3081s33
