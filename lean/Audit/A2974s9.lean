import Mathlib

set_option autoImplicit false

namespace Audit.A2974s9

def deletionMap {m : Nat} (F : Finset (Set (Fin m))) (i : Fin m) :
    {A // A ∈ F} → Set (Fin m) :=
  fun A => A.1 \ {i}

def claim_1 : Prop :=
  ∃ (m : Nat) (F : Finset (Set (Fin m))) (i : Fin m),
    2 ≤ m ∧
    (∀ A B : Set (Fin m), A ∈ F → B ∈ F → A ∪ B ∈ F) ∧
    F.sup (fun A : Set (Fin m) => A) = (Set.univ : Set (Fin m)) ∧
    ∃ A B : {A // A ∈ F},
      A ≠ B ∧ deletionMap F i A = deletionMap F i B

end Audit.A2974s9
