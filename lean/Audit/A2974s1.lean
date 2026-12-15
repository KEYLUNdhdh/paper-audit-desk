import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s1

def countIn (F : Finset (Finset ℕ)) (j : ℕ) : ℕ := (F.filter fun A => j ∈ A).card
def unionClosedF (F : Finset (Finset ℕ)) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
def deletedFamily (F : Finset (Finset ℕ)) (i : ℕ) : Finset (Finset ℕ) := F.image fun A => A \ {i}
def claim_1 : Prop := ∀ (m : ℕ) (F : Finset (Finset ℕ)) (i j : ℕ) (c : ℝ), 2 ≤ m → i ∈ Finset.Icc 1 m → j ∈ Finset.Icc 1 m → j ≠ i → (∀ A ∈ F, A ⊆ Finset.Icc 1 m) → F.biUnion id = Finset.Icc 1 m → unionClosedF F → 0 < c → c ≤ 1 → ((countIn (deletedFamily F i) j : ℝ) / (deletedFamily F i).card ≥ c) → (countIn F j : ℝ) / F.card ≥ 1 / (1 + 2 * (1 - c) / c)

end Audit.A2974s1
