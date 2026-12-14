import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s21

noncomputable def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (Sig1 Sig2 : ℕ → Ω → ℝ) (σ : ℝ), 2 * σ = 1 →
    ∃ e1 e2 : ℕ → ℝ,
      Filter.Tendsto e1 Filter.atTop (nhds 0) ∧
      Filter.Tendsto e2 Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun n => P {ω | Sig1 n ω = (1 / 2 + e1 n) * (n : ℝ) ∧
          Sig2 n ω < (2 * σ + e2 n) * Real.sqrt (n : ℝ) ∧
          Sig2 n ω < (1 + e2 n) * Real.sqrt (n : ℝ)})
        Filter.atTop (nhds 1)

end Audit.A3672s21
