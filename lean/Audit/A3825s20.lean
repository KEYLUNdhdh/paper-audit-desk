import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3825s20

def claim_1 : Prop :=
  ∀ (μ : MeasureTheory.Measure ℕ) [MeasureTheory.IsProbabilityMeasure μ]
    (cnt : ℕ → ℝ) (ω Δ δ : ℝ) (m n : ℕ),
    (μ {r : ℕ | |cnt r - (ω + Δ) * ((m : ℝ) * (n : ℝ))| < δ * ((m : ℝ) * (n : ℝ))}).toReal <
      2 * Real.exp (-2 * δ ^ 2 * ((m : ℝ) * (n : ℝ)))

end Audit.A3825s20
