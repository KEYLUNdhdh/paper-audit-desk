import Mathlib

set_option autoImplicit false

namespace Audit.A2974s15

def IsUnionClosed (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
def claim_1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset ℕ)), 2 ≤ m →
    (∀ A ∈ F, A ⊆ Finset.Icc 1 m) →
    F.biUnion (fun A => A) = Finset.Icc 1 m →
    IsUnionClosed F →
    ∀ A ∈ F, A.card = 1 →
      (1 / ((2 : ℚ) ^ (A.card - 1) + 1)) = (1 / 2 : ℚ)

end Audit.A2974s15
