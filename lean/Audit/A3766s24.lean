import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3766s24

noncomputable def laplacePdf (lam x : ℝ) : ℝ :=
  (2 * lam)⁻¹ * Real.exp (-|x| / lam)

noncomputable def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (lam δ : ℝ), 0 < lam → 0 < δ →
    ∀ (X : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i)) →
      ProbabilityTheory.iIndepFun X μ →
      (∀ i j, ProbabilityTheory.IdentDistrib (X i) (X j) μ μ) →
      (∀ i, MeasureTheory.Measure.map (X i) μ =
        MeasureTheory.volume.withDensity
          (fun x => ENNReal.ofReal (laplacePdf lam x))) →
      (μ {ω | δ ≤ |(∑ i, X i ω) / (n : ℝ)|}).toReal =
        Real.exp (-(δ ^ 2 * (n : ℝ)) / (4 * lam ^ 2))

end Audit.A3766s24
