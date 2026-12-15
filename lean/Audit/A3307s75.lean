import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s75

open Filter

def PositiveUpperDensity (A : Set ℕ) : Prop :=
  0 < Filter.limsup
    (fun N : ℕ => ((Set.Icc 1 N ∩ A).ncard : ℝ) / (N : ℝ))
    Filter.atTop

def DistinctSumSubset (A : Set ℕ) : Prop :=
  ∃ (t : ℕ) (B : Set ℕ), B.Infinite ∧
    ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → t + (b₁ + b₂) ∈ A

def ContainsInfiniteSumset (A : Set ℕ) : Prop :=
  ∃ (B C : Set ℕ), B.Infinite ∧ C.Infinite ∧
    ∀ b ∈ B, ∀ c ∈ C, b + c ∈ A

def claim_1 : Prop :=
  (∀ A : Set ℕ, PositiveUpperDensity A → DistinctSumSubset A) →
  ∀ A : Set ℕ, PositiveUpperDensity A → ContainsInfiniteSumset A

end Audit.A3307s75
