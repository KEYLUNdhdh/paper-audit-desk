import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s8

def shiftSet (A : Set ℕ) (m : ℕ) : Set ℕ :=
  {n : ℕ | n + m ∈ A}

def isFolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
    ∀ m : ℕ, Filter.Tendsto
      (fun N : ℕ => ((((Φ N).image (fun x : ℕ => x + m) \ Φ N) ∪
        (Φ N \ (Φ N).image (fun x : ℕ => x + m))).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 0)

def densityAlong (Φ : ℕ → Finset ℕ) (A : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto
    (fun N : ℕ => ((A ∩ (Φ N : Set ℕ)).ncard : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop (nhds d)

def densityExists (Φ : ℕ → Finset ℕ) (A : Set ℕ) : Prop :=
  ∃ d : ℝ, densityAlong Φ A d

def claim_1 : Prop :=
  ∀ A : Set ℕ,
    (∃ Φ : ℕ → Finset ℕ, isFolnerSeq Φ ∧
      ∃ L : Set ℕ, ∃ ε : ℝ, ε > 0 ∧
        (∀ m : ℕ, densityExists Φ (shiftSet A m ∩ L)) ∧
        (∀ F : Finset ℕ, (F : Set ℕ) ⊆ L →
          ((⋂ ℓ ∈ (F : Set ℕ), shiftSet A ℓ) ∩
            {m : ℕ | ∃ d : ℝ, densityAlong Φ (shiftSet A m ∩ L) d ∧ d > ε}).Infinite)) →
    ∃ B : Set ℕ, ∃ C : Set ℕ, B.Infinite ∧ C.Infinite ∧
      {n : ℕ | ∃ b ∈ B, ∃ c ∈ C, b + c = n} ⊆ A

end Audit.A3307s8
