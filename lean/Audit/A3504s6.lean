import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s6

noncomputable def condProbGtFun {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (R A Y : Ω → ℝ) (a y t : ℝ) : ℝ :=
  ((μ {ω | t < R ω ∧ A ω = a ∧ Y ω = y}) / (μ {ω | A ω = a ∧ Y ω = y})).toReal
noncomputable def rocPointFun {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (R A Y : Ω → ℝ) (a t : ℝ) : ℝ × ℝ :=
  (condProbGtFun μ R A Y a 0 t, condProbGtFun μ R A Y a 1 t)
noncomputable def kolmogorovDistFun {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (R Rp A Y : Ω → ℝ) : ℝ :=
  sSup {z : ℝ | ∃ a y t : ℝ, (a = 0 ∨ a = 1) ∧ (y = 0 ∨ y = 1) ∧ t ∈ Set.Icc 0 1 ∧ z = |condProbGtFun μ R A Y a y t - condProbGtFun μ Rp A Y a y t|}
noncomputable def claim_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (R Rp A Y : Ω → ℝ),
    Measurable R → Measurable Rp → Measurable A → Measurable Y → (∀ ω, R ω ∈ Set.Icc 0 1) → (∀ ω, Rp ω ∈ Set.Icc 0 1) →
    ∀ p : ℝ × ℝ, ∀ a : ℝ, (a = 0 ∨ a = 1) → (∃ t : ℝ, t ∈ Set.Icc 0 1 ∧ p = rocPointFun μ R A Y a t) →
    ∃ q : ℝ × ℝ, (∃ t : ℝ, t ∈ Set.Icc 0 1 ∧ q = rocPointFun μ Rp A Y a t) ∧ Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) ≤ Real.sqrt 2 * kolmogorovDistFun μ R Rp A Y

end Audit.A3504s6
