import Mathlib

set_option autoImplicit false

namespace Audit.A2861s3

def FiniteColoring (r : Nat) (C : Fin r → Set Nat) : Prop := ⋃ i, C i = Set.univ
def MonoAP (ell : Nat) (C : Set Nat) : Prop := ∃ a d : Nat, ∀ j : Nat, j < ell → a + j * d ∈ C
def claim_1 : Prop := ∀ ell : Nat, ((∀ (r : Nat) (C : Fin r → Set Nat), FiniteColoring r C → ∃ i, MonoAP ell (C i)) ↔ ∃ W : Ultrafilter (Nat × Nat), ∀ j : Nat, j < ell → Ultrafilter.map (fun p : Nat × Nat => p.1 + 0 * p.2) W = Ultrafilter.map (fun p : Nat × Nat => p.1 + j * p.2) W)

end Audit.A2861s3
