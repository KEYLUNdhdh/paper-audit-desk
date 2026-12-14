import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3766s12

noncomputable def laplaceMeasure (lam : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.withDensity MeasureTheory.volume
    (fun x => ENNReal.ofReal ((1 / (2 * lam)) * Real.exp (-(|x| / lam))))
noncomputable def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (b ε τ β : ℝ) (D : Type) [MeasurableSpace D]
      (DD : MeasureTheory.Measure D) (g : D → ℝ)
      (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      (z : ℕ → Ω → D) (η : ℕ → Ω → ℝ) (n : ℕ),
      0 < b → 0 < ε → 0 < τ → 0 < β →
      MeasureTheory.IsProbabilityMeasure DD →
      MeasureTheory.IsProbabilityMeasure μ →
      (∀ u : D, -b ≤ g u ∧ g u ≤ b) →
      ProbabilityTheory.iIndepFun z μ →
      ProbabilityTheory.iIndepFun η μ →
      ProbabilityTheory.iIndepFun (fun i ω => (z i ω, η i ω)) μ →
      (∀ i : ℕ, ProbabilityTheory.IdentDistrib (z i) id μ DD) →
      (∀ i : ℕ, ProbabilityTheory.IdentDistrib (η i) id μ (laplaceMeasure (2 * b / ε))) →
      c * (Real.logb 2 (1 / β) * b ^ 2 / (ε ^ 2 * τ ^ 2)) ≤ (n : ℝ) →
      ENNReal.ofReal (1 - β) ≤
        μ {ω | |(∑ i ∈ Finset.range n, (g (z i ω) + η i ω)) / (n : ℝ) -
            (∫ u, g u ∂DD)| ≤ τ}

end Audit.A3766s12
