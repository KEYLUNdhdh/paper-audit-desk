import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s17

def suppOf {m : ℕ} {F : Type} [DecidableEq F] [Zero F] (v : Fin m → F) : Finset (Fin m) :=
  Finset.univ.filter (fun i => v i ≠ 0)

def IsDropAtMostOne {α : Type} [DecidableEq α] (A W : Finset α) : Prop :=
  W ⊆ A ∧ A.card ≤ W.card + 1

def claim_1 : Prop :=
  ∀ (n t : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (P : ℕ → Finset (Fin n)) (v : ℕ → Fin n → F),
    (∀ i : ℕ, i ≤ t → suppOf (v i) = P i) →
    (∀ a ∈ suppOf (v 0), ∀ b ∈ suppOf (v 0), v 0 a = v 0 b) →
    (∀ i : ℕ, 1 ≤ i → i ≤ t →
      ∀ a ∈ suppOf (v i), ∀ b ∈ suppOf (v i), v i a = v i b → a = b) →
    ∀ i : ℕ, 1 ≤ i → i ≤ t →
    ∀ α β : F, α ≠ 0 → β ≠ 0 →
      ∃ W : Finset (Fin n),
        IsDropAtMostOne (P 0 ∩ P i) W ∧
        suppOf (fun j => α * v 0 j + β * v i j) =
          (P 0 \ P i) ∪ W ∪ (P i \ P 0)

end Audit.A3759s17
