import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3766s24

noncomputable def laplaceMeasure (lam : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.withDensity MeasureTheory.volume
    (fun x => ENNReal.ofReal ((1 / (2 * lam)) * Real.exp (-(|x| / lam))))
noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (lam δ : ℝ) (Ω : Type) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : ℕ → Ω → ℝ),
    0 < lam → 0 < δ →
    MeasureTheory.IsProbabilityMeasure μ →
    ProbabilityTheory.iIndepFun X μ →
    (∀ i : ℕ, ProbabilityTheory.IdentDistrib (X i) id μ (laplaceMeasure lam)) →
    (μ {ω | δ ≤ |(∑ i ∈ Finset.range n, X i ω) / (n : ℝ)|}).toReal =
      Real.exp (-(δ ^ 2 * (n : ℝ)) / (4 * lam ^ 2))

end Audit.A3766s24
