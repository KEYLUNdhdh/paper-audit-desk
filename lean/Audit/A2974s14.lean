import Mathlib

set_option autoImplicit false

namespace Audit.A2974s14

def IsUnionClosed (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
def Deg (F : Finset (Finset ℕ)) (x : ℕ) : ℕ :=
  (F.filter (fun A => x ∈ A)).card
def claim_1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset ℕ)), 2 ≤ m →
    (∀ A ∈ F, A ⊆ Finset.Icc 1 m) →
    F.biUnion (fun A => A) = Finset.Icc 1 m →
    IsUnionClosed F →
    ∀ A ∈ F, 2 ≤ A.card → ∃ y ∈ A,
      (Deg F y : ℚ) ≥ (1 / ((2 : ℚ) ^ (A.card - 2) + 1)) * (F.card : ℚ)

end Audit.A2974s14
