import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s17

def supp {n : ℕ} {F : Type} [Field F] [DecidableEq F] (v : Fin n → F) : Finset (Fin n) :=
  Finset.univ.filter fun i => v i ≠ 0
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F], ∀ (n t : ℕ) (P : Fin (t + 1) → Finset (Fin n)),
    n + 1 ≤ Fintype.card F →
    ∃ v : Fin (t + 1) → Fin n → F,
      (∀ i, supp (v i) = P i) ∧
      (∀ a ∈ P 0, ∀ b ∈ P 0, v 0 a = v 0 b) ∧
      (∀ i : Fin t, ∀ a ∈ P i.succ, ∀ b ∈ P i.succ, a ≠ b → v i.succ a ≠ v i.succ b) ∧
      ∀ i : Fin t, ∀ α β : F, α ≠ 0 → β ≠ 0 →
        ∃ C : Finset (Fin n), C ⊆ P 0 ∩ P i.succ ∧
          (P 0 ∩ P i.succ).card ≤ C.card + 1 ∧ C.card ≤ (P 0 ∩ P i.succ).card ∧
          supp (fun x => α * v 0 x + β * v i.succ x) =
            (P 0 \ P i.succ) ∪ C ∪ (P i.succ \ P 0)

end Audit.A3759s17
