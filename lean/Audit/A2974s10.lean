import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s10

def unionClosedF (F : Finset (Finset ℕ)) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
def deletedFamily (F : Finset (Finset ℕ)) (i : ℕ) : Finset (Finset ℕ) := F.image fun A => A \ {i}
def claim_1 : Prop := ∀ (m : ℕ) (F : Finset (Finset ℕ)), 2 ≤ m → (∀ A ∈ F, A ⊆ Finset.Icc 1 m) → F.biUnion id = Finset.Icc 1 m → unionClosedF F → unionClosedF (deletedFamily F 1) ∧ (deletedFamily F 1).biUnion id = Finset.Icc 2 m

end Audit.A2974s10
