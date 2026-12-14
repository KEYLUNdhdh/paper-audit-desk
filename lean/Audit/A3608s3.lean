import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s3

noncomputable def avg_runtime (n k μ : ℝ) : ℝ :=
  (1 / k) * (1 + (1 / μ) * Real.log (n / (n - k)))

def claim_1 : Prop :=
  ∀ (n : ℝ) (μ : ℝ), 0 < n → 0 < μ →
  ∃ (W : ℝ), W ≤ -1 ∧ W * Real.exp W = -Real.exp (-μ - 1) ∧
  (let k_star := (1 + 1 / W) * n;
   0 < k_star ∧ k_star < n ∧
   (∀ k : ℝ, 0 < k → k < n → avg_runtime n k μ ≥ avg_runtime n k_star μ) ∧
   avg_runtime n k_star μ = -W / (μ * n))

end Audit.A3608s3
