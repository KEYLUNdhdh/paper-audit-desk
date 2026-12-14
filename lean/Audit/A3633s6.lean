import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633s6

open MeasureTheory
noncomputable def subgaussianRV {Ω : Type} [MeasurableSpace Ω] (meas : Measure Ω) (Y : Ω → ℝ) (tau : ℝ) : Prop :=
  0 < tau ∧ ∀ lam : ℝ, ∫ ω, Real.exp (lam * Y ω) ∂meas ≤ Real.exp (lam ^ 2 * tau ^ 2 / 2)
noncomputable def varianceRV {Ω : Type} [MeasurableSpace Ω] (meas : Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - ∫ x, X x ∂meas) ^ 2 ∂meas
noncomputable def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (meas : Measure Ω) [IsProbabilityMeasure meas]
    (X Y : Ω → ℝ) (tau : ℝ),
    Measurable X → Measurable Y → subgaussianRV meas Y tau → tau ≤ 1 / 3 →
    (∫ ω, X ω * Real.exp (Y ω) ∂meas ≤
      (∫ ω, X ω ∂meas) + Real.sqrt (∫ ω, X ω ^ 2 ∂meas) * (tau + 3 * tau ^ 2)) ∧
    ((∫ ω, X ω ∂meas) + Real.sqrt (∫ ω, X ω ^ 2 ∂meas) * (tau + 3 * tau ^ 2) ≤
      (∫ ω, X ω ∂meas) + (Real.sqrt (varianceRV meas X) + (∫ ω, X ω ∂meas)) * (tau + 3 * tau ^ 2))

end Audit.A3633s6
