import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s22

def claim_1 : Prop :=
  ∃ (ε₁ ε₂ ε₃ ε₄ : ℕ → ℝ),
    Filter.Tendsto ε₁ Filter.atTop (nhds 0) ∧
    Filter.Tendsto ε₂ Filter.atTop (nhds 0) ∧
    Filter.Tendsto ε₃ Filter.atTop (nhds 0) ∧
    Filter.Tendsto ε₄ Filter.atTop (nhds 0) ∧
    (∀ n : ℕ, n ≥ 1 →
      let lhs := ((1/2 : ℝ) + ε₁ n) * (n : ℝ) ^ (3/2 : ℝ)
      let rhs1 := ((1/2 : ℝ) + ε₂ n) * (n : ℝ)
      let rhs2 := (((1/4 : ℝ) + ε₃ n) * (n : ℝ) ^ 2) / (((1 : ℝ) + ε₄ n) * Real.sqrt (n : ℝ))
      let rhs := rhs1 + rhs2
      let rhs_eq := ((1/4 : ℝ) + ε₁ n) * (n : ℝ) ^ (3/2 : ℝ)
      lhs > rhs ∧ rhs = rhs_eq)

end Audit.A3672s22
