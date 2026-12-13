import Mathlib

set_option autoImplicit false

namespace Audit.A2861s1

def FiniteColoring (r : Nat) (C : Fin r → Set Nat) : Prop := ⋃ i, C i = Set.univ
def claim_1 : Prop := ∀ Gfam : Set (Set Nat), ((∀ (r : Nat) (C : Fin r → Set Nat), FiniteColoring r C → ∃ G ∈ Gfam, ∃ i, G ⊆ C i) ↔ ∃ U : Ultrafilter Nat, ∀ A : Set Nat, A ∈ U → ∃ G ∈ Gfam, G ⊆ A)

end Audit.A2861s1
