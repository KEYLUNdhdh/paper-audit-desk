import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s2

def claim_1 : Prop :=
  ∀ (n : ℝ) (μ : ℝ), n > 0 → μ > 0 →
  let f := fun (k : ℝ) => (1 / k) * (1 + (k / (n * μ)) * Real.log k)
  ((μ ≥ 1 → ∀ k : ℝ, 1 ≤ k → k ≤ n → f n ≤ f k) ∧
   ((∃ v : ℕ, (v : ℝ) > 1 ∧ μ = 1 / (v : ℝ)) →
    (∀ k : ℝ, 1 ≤ k → k ≤ n → f (μ * n) ≤ f k) ∧
    f (μ * n) = (1 / (n * μ)) * (1 + Real.log (n * μ))))

end Audit.A3608s2
