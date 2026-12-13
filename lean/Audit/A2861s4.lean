import Mathlib

set_option autoImplicit false

namespace Audit.A2861s4

def FiniteColoring (r : Nat) (C : Fin r → Set Nat) : Prop := ⋃ i, C i = Set.univ
def claim_1 : Prop := ∀ (ell : Nat) (r : Nat) (C : Fin r → Set Nat), FiniteColoring r C → ∃ (i : Fin r) (a d : Nat), ∀ j : Nat, j < ell → a + j * d ∈ C i

end Audit.A2861s4
