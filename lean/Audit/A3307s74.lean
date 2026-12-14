import Mathlib

set_option autoImplicit false

namespace Audit.A3307s74

noncomputable def upperDensInit (A : Set ℕ) : ℝ :=
  Filter.limsup
    (fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ) / (N : ℝ))
    Filter.atTop

def lethSet : Set ℕ :=
  ⋃ n : ℕ, ⋃ _ : ∃ m : ℕ, n = m + 1,
    { k : ℕ | (4 : ℝ) ^ n ≤ (k : ℝ) ∧ (k : ℝ) ≤ (3 / 2 : ℝ) * (4 : ℝ) ^ n }

def claim_1 : Prop :=
  ∃ A : Set ℕ,
    0 < upperDensInit A ∧
    (∀ t : ℕ, ∀ B : Set ℕ, B.Infinite →
      ¬ ∀ b₁ : ℕ, b₁ ∈ B → ∀ b₂ : ℕ, b₂ ∈ B → b₁ ≠ b₂ →
        t + (b₁ + b₂) ∈ A) ∧
    A = lethSet

end Audit.A3307s74
