import Mathlib

set_option autoImplicit false

namespace Audit.A2974s11

def IsUnionClosed (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
def Deg (F : Finset (Finset ℕ)) (x : ℕ) : ℕ :=
  (F.filter (fun A => x ∈ A)).card
def claim_1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset ℕ)), 2 ≤ m →
    (∀ A ∈ F, A ⊆ Finset.Icc 1 m) →
    F.biUnion (fun A => A) = Finset.Icc 1 m →
    IsUnionClosed F →
    ∀ k : ℕ, 1 ≤ k → k < m → Deg F (k + 1) ≤ Deg F k

end Audit.A2974s11
