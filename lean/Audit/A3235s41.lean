import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3235s41

def CompletelyMonotonicOnPositive (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ t : ℝ, 0 < t → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k f t

def HasNondecreasingMeasureLaplaceRepresentation (f : ℝ → ℝ) : Prop :=
  ∃ μ : MeasureTheory.Measure ℝ, ∃ σ : ℝ → ℝ,
    ((σ = fun s => (μ (Set.Iic s)).toReal) ∧ Monotone σ ∧
    ∀ t : ℝ, 0 < t →
      MeasureTheory.IntegrableOn (fun s => Real.exp (-t * s)) (Set.Ioi 0) μ ∧
      f t = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-t * s) ∂μ)

def claim_1 : Prop :=
  ∀ f : ℝ → ℝ,
    CompletelyMonotonicOnPositive f ↔
    HasNondecreasingMeasureLaplaceRepresentation f

end Audit.A3235s41
