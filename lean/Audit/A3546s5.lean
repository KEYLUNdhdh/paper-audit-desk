import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s5

noncomputable def invGamma (θ : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity
    (fun x => ENNReal.ofReal (if 0 < x then (Real.Gamma θ)⁻¹ * x ^ (-θ - 1) * Real.exp (-(x⁻¹)) else 0))

def claim_1 : Prop :=
  ∀ (N ℓ : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (α β : ℕ → ℝ)
    (η b η' b' ζ : ℕ → Ω → ℝ),
    1 ≤ ℓ → ℓ < N →
    (∀ k, ℓ < k → k ≤ N → 0 < α k) →
    (∀ k, ℓ ≤ k → k ≤ N → 0 < β k) →
    (∀ k, ℓ < k → k ≤ N → β k = β ℓ + α k) →
    (∀ k, Measurable (η k)) →
    (∀ k, Measurable (b k)) →
    (∀ k, Measurable (η' k)) →
    (∀ k, Measurable (b' k)) →
    (∀ k, Measurable (ζ k)) →
    (∀ ω, ∀ k, ℓ < k → k ≤ N → 0 < η k ω) →
    (∀ ω, ∀ k, ℓ ≤ k → k ≤ N → 0 < b k ω) →
    (∀ ω, ∀ k, ℓ < k → k ≤ N → 0 < η' k ω) →
    (∀ ω, ∀ k, ℓ < k → k ≤ N → 0 < b' k ω) →
    (∀ ω, ∀ k, ℓ ≤ k → k ≤ N → 0 < ζ k ω) →
    (∀ ω, ζ ℓ ω = b ℓ ω) →
    (∀ ω, ∀ k, ℓ < k → k ≤ N → ζ k ω = b k ω * (1 + ζ (k - 1) ω / η k ω)) →
    (∀ ω, ∀ k, ℓ < k → k ≤ N → η' k ω = b k ω * (1 + η k ω / ζ (k - 1) ω)) →
    (∀ ω, ∀ k, ℓ < k → k ≤ N → b' k ω = ((ζ (k - 1) ω)⁻¹ + (η k ω)⁻¹)⁻¹) →
    ProbabilityTheory.iIndepFun
      (Sum.elim
        (fun k : {k : ℕ // ℓ < k ∧ k ≤ N} => η k.1)
        (fun k : {k : ℕ // ℓ ≤ k ∧ k ≤ N} => b k.1)) μ →
    (∀ k, ℓ < k → k ≤ N → MeasureTheory.Measure.map (η k) μ = invGamma (α k)) →
    (∀ k, ℓ ≤ k → k ≤ N → MeasureTheory.Measure.map (b k) μ = invGamma (β k)) →
    ProbabilityTheory.iIndepFun
      (Sum.elim
        (Sum.elim
          (fun k : {k : ℕ // ℓ < k ∧ k ≤ N} => η' k.1)
          (fun k : {k : ℕ // ℓ < k ∧ k ≤ N} => b' k.1))
        (fun _ : Unit => ζ N)) μ ∧
    (∀ k, ℓ < k → k ≤ N → MeasureTheory.Measure.map (η' k) μ = invGamma (α k)) ∧
    (∀ k, ℓ < k → k ≤ N → MeasureTheory.Measure.map (b' k) μ = invGamma (β k)) ∧
    MeasureTheory.Measure.map (ζ N) μ = invGamma (β ℓ)

end Audit.A3546s5
