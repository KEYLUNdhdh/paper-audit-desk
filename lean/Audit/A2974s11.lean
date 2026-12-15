import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s11

def countIn (F : Finset (Finset ℕ)) (j : ℕ) : ℕ := (F.filter fun A => j ∈ A).card
def unionClosedF (F : Finset (Finset ℕ)) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
def claim_1 : Prop := ∀ (m : ℕ) (F : Finset (Finset ℕ)), 2 ≤ m → (∀ A ∈ F, A ⊆ Finset.Icc 1 m) → F.biUnion id = Finset.Icc 1 m → unionClosedF F → ∀ k : ℕ, 1 ≤ k → k < m → countIn F (k + 1) ≤ countIn F k

end Audit.A2974s11
