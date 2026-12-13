import Mathlib

set_option autoImplicit false

namespace Audit.A2974s13

def IsUnionClosed (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
def Deg (F : Finset (Finset ℕ)) (x : ℕ) : ℕ :=
  (F.filter (fun A => x ∈ A)).card
def claim_1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset ℕ)), 2 ≤ m →
    (∀ A ∈ F, A ⊆ Finset.Icc 1 m) →
    F.biUnion (fun A => A) = Finset.Icc 1 m →
    IsUnionClosed F →
    ∀ A ∈ F, 1 ≤ A.card → ∀ x ∈ A,
      (Deg F x : ℚ) ≥ (1 / ((2 : ℚ) ^ (A.card - 1) + 1)) * (F.card : ℚ)

end Audit.A2974s13
