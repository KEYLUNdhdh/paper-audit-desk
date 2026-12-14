import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3330s4

def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ℙ]
    (n : ℕ) (p ε b lam : ℝ) (U : Ω → ℝ),
    Measurable U →
    MeasureTheory.Integrable U ℙ →
    0 ≤ p →
    p ≤ 1 →
    0 < ε →
    0 < lam →
    (∃ Vseq : ℕ → Ω → ℝ,
      (∀ i, Measurable (Vseq i)) ∧
      ProbabilityTheory.iIndepFun Vseq ℙ ∧
      (∀ ω, ∑ i ∈ Finset.Icc 1 n, Vseq i ω = U ω) ∧
      (∀ i ∈ Finset.Icc 1 n, ∀ ω,
        Vseq i ω ≤ (∫ ω', Vseq i ω' ∂ℙ) + b)) →
    (∀ k : ℕ, ℙ {ω | U ω = (k : ℝ)} =
      ENNReal.ofReal ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k))) →
    let μ := ∫ ω, U ω ∂ℙ;
    ℙ {ω | ε * μ ≤ |U ω - μ|} ≤
      ENNReal.ofReal (2 * Real.exp (-((ε ^ 2 * μ) / 2)))

end Audit.A3330s4
