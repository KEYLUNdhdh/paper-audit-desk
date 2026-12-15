import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s13

def countIn (F : Finset (Finset ℕ)) (j : ℕ) : ℕ := (F.filter fun A => j ∈ A).card
def unionClosedF (F : Finset (Finset ℕ)) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
def claim_1 : Prop := ∀ (m : ℕ) (F : Finset (Finset ℕ)), 2 ≤ m → (∀ A ∈ F, A ⊆ Finset.Icc 1 m) → F.biUnion id = Finset.Icc 1 m → unionClosedF F → ∀ A ∈ F, 1 ≤ A.card → ∀ x ∈ A, (countIn F x : ℝ) ≥ (1 / ((2 : ℝ) ^ (A.card - 1) + 1)) * F.card

end Audit.A2974s13
