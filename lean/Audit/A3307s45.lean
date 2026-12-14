import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s45

open scoped Classical in
noncomputable def upperDens (A : Set ℕ) (Φ : ℕ → Finset ℕ) : ℝ :=
  Filter.atTop.limsup (fun N ↦ ((A ∩ (Φ N : Set ℕ)).ncard : ℝ) / (Φ N).card)

def isFolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N ↦ (((Φ N).image (· + m) \ Φ N ∪ Φ N \ (Φ N).image (· + m)).card : ℝ) / (Φ N).card)
    Filter.atTop (nhds 0)

def claim_1 : Prop :=
  ∀ A : Set ℕ, (∃ Φ : ℕ → Finset ℕ, isFolnerSeq Φ ∧ 0 < upperDens A Φ) →
  ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧
    {n : ℕ | ∃ b ∈ B, ∃ c ∈ C, n = b + c} ⊆ A

end Audit.A3307s45
