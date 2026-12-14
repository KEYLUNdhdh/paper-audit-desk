import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s2

noncomputable def repetitionCodedAverageRuntime (n k mu : ℝ) : ℝ :=
  (1 / k) * (1 + (k / (n * mu)) * Real.log k)

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ mu : ℝ, 0 < mu →
      ∀ k : ℝ, 1 ≤ k → k ≤ (n : ℝ) →
        (1 ≤ mu →
          repetitionCodedAverageRuntime n k mu ≥
            repetitionCodedAverageRuntime n (n : ℝ) mu) ∧
        (∀ v : ℕ, 1 < v →
          mu = 1 / (v : ℝ) →
          (n : ℝ) / (v : ℝ) = k →
          repetitionCodedAverageRuntime n k mu ≥
            repetitionCodedAverageRuntime n ((n : ℝ) / (v : ℝ)) mu ∧
          repetitionCodedAverageRuntime n ((n : ℝ) / (v : ℝ)) mu =
            (1 / ((n : ℝ) * mu)) * (1 + Real.log ((n : ℝ) * mu)))

end Audit.A3608s2
