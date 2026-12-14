import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s10

def claim_1 : Prop :=
  ∀ (N : ℕ) (τ α αM γ Pprob : ℝ) (n : ℕ) (tcard : ℝ),
    0 < τ →
    τ < 1 →
    τ ≤ 0.44 →
    0 < α →
    α < 1 →
    αM ≤ α →
    γ ^ 2 = 2 * ((1 + Real.sqrt 5) / 2) ^ 2 / (1 - τ) →
    tcard ≤ αM ^ 2 / γ ^ 2 * |τ * (N : ℝ)| / (n : ℝ) →
    |τ * (N : ℝ)| / (n : ℝ) < tcard + 1 →
    4 ≤ n →
    (((2 * (n : ℝ) - 1) ^ (2 * n) *
        (N : ℝ) * tcard ^ (2 * n) /
        (Real.exp 1 * Real.log ((1 - τ) / τ)) ^ (2 * n - 1) ≤
      2 ^ (n + 1) * Real.exp (-(n : ℝ)) * (n : ℝ) ^ n *
        (τ / (1 - τ)) ^ n * (N : ℝ) ^ n * tcard ^ n) ∧
     Pprob ≤ 2 * (α / γ) ^ 2 * Real.exp (-(n : ℝ)) * |τ * (N : ℝ)|)

end Audit.A3370s10
