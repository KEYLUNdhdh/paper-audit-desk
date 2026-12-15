import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s74

noncomputable def initRatio (A : Set ℕ) (N : ℕ) : ℝ :=
  ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ)
def lethSet : Set ℕ :=
  {x | ∃ n : ℕ, 1 ≤ n ∧ 4 ^ n ≤ x ∧ x ≤ 3 * 4 ^ n / 2}
def claim_1 : Prop :=
  ∃ A : Set ℕ, A = lethSet ∧
    0 < Filter.limsup (initRatio A) Filter.atTop ∧
    ∀ (B : Set ℕ) (t : ℕ), B.Infinite →
      ¬ (∀ b ∈ B, b + b + t ∈ A)

end Audit.A3307s74
