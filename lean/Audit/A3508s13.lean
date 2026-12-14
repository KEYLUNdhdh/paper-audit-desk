import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3508s13

def claim_1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    let orthogonalSet := {A : Matrix (Fin n) (Fin n) (ZMod 2) | A * A.transpose = 1}
    let permSet := {A : Matrix (Fin n) (Fin n) (ZMod 2) | ∃ σ : Equiv.Perm (Fin n), A = fun i j => if σ i = j then 1 else 0}
    let transSet := {A : Matrix (Fin n) (Fin n) (ZMod 2) | ∃ u : Fin n → ZMod 2, (Finset.univ.filter (fun i => u i = 1)).card = 4 ∧ A = fun i j => u i * u j}
    ∀ A : Matrix (Fin n) (Fin n) (ZMod 2), A ∈ orthogonalSet ↔
      ∃ (l : List (Matrix (Fin n) (Fin n) (ZMod 2))),
        (∀ B ∈ l, B ∈ permSet ∨ B ∈ transSet ∨ ∃ B' ∈ permSet ∪ transSet, B * B' = 1) ∧
        A = l.prod

end Audit.A3508s13
