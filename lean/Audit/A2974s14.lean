import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s14

def countIn (F : Finset (Finset ℕ)) (j : ℕ) : ℕ := (F.filter fun A => j ∈ A).card
def unionClosedF (F : Finset (Finset ℕ)) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
def claim_1 : Prop := ∀ (m : ℕ) (F : Finset (Finset ℕ)), 2 ≤ m → (∀ A ∈ F, A ⊆ Finset.Icc 1 m) → F.biUnion id = Finset.Icc 1 m → unionClosedF F → ∀ A ∈ F, 2 ≤ A.card → ∃ y ∈ A, (countIn F y : ℝ) ≥ (1 / ((2 : ℝ) ^ (A.card - 2) + 1)) * F.card

end Audit.A2974s14
