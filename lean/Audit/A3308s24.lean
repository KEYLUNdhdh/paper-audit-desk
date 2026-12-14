import Mathlib

set_option autoImplicit false

namespace Audit.A3308s24

def CompletelyMonotonicOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ k : ℕ, ∀ x ∈ I, (-1 : ℝ)^k * iteratedDeriv k f x ≥ 0

def claim_1 : Prop :=
  ∀ f : ℝ → ℝ,
    CompletelyMonotonicOn f (Set.Ioi 0) ↔
    ∃ μ : MeasureTheory.Measure ℝ,
      (μ (Set.Iio 0) = 0) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), f t = ∫ s in Set.Ioi 0, Real.exp (-t * s) ∂μ)

end Audit.A3308s24
