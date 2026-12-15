import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2861s1

def FiniteColoring (r : ℕ) (C : Fin r → Set ℕ) : Prop := ⋃ i, C i = Set.univ

def claim_1 : Prop :=
  ∀ G : Set (Set ℕ),
    (∀ r : ℕ, ∀ C : Fin r → Set ℕ, FiniteColoring r C →
      ∃ i : Fin r, ∃ g ∈ G, g ⊆ C i) ↔
    (∃ U : Ultrafilter ℕ, ∀ A ∈ U.toFilter, ∃ g ∈ G, g ⊆ A)

end Audit.A2861s1
