import Mathlib

set_option autoImplicit false

namespace Audit.A3330s4

def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (Ωm : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure Ωm]
    (n : ℕ) (p μ ε b : ℝ) (U : Ω → ℕ) (Ui : Fin n → Ω → ℝ),
    Measurable U →
    (∀ i, Measurable (Ui i)) →
    MeasureTheory.Integrable (fun ω => (U ω : ℝ)) Ωm →
    (∀ i, MeasureTheory.Integrable (Ui i) Ωm) →
    ProbabilityTheory.iIndepFun Ui Ωm →
    (∀ ω, (U ω : ℝ) = ∑ i, Ui i ω) →
    (∀ i ω, Ui i ω ≤ (∫ ω', Ui i ω' ∂Ωm) + b) →
    0 ≤ p →
    p ≤ 1 →
    0 < ε →
    μ = ∫ ω, (U ω : ℝ) ∂Ωm →
    (∀ k : ℕ, Ωm {ω | U ω = k} =
      ENNReal.ofReal ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k))) →
    Ωm {ω | ε * μ ≤ |(U ω : ℝ) - μ|} ≤
      ENNReal.ofReal (2 * Real.exp (-(ε ^ 2 * μ) / 2))

end Audit.A3330s4
