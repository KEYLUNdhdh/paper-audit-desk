import Mathlib

set_option autoImplicit false

namespace Audit.A2974s10

def IsUnionClosed (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
def claim_1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset ℕ)), 2 ≤ m →
    (∀ A ∈ F, A ⊆ Finset.Icc 1 m) →
    F.biUnion (fun A => A) = Finset.Icc 1 m →
    IsUnionClosed F →
    let G : Finset (Finset ℕ) := F.image (fun A => A \ {1})
    IsUnionClosed G ∧ G.biUnion (fun A => A) = Finset.Icc 2 m

end Audit.A2974s10
