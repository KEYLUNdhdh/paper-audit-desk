import Mathlib

set_option autoImplicit false

namespace Audit.A3307s6

open Filter Topology Finset MeasureTheory
def claim_1 : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (B : ℕ → Set α) (ε : ℝ),
    (∀ n, MeasurableSet (B n)) →
    0 < ε →
    (∀ n, ε ≤ (μ (B n)).toReal) →
    ∃ σ : ℕ → ℕ, Function.Injective σ ∧
      ∀ n, 0 < μ (⋂ i ∈ Finset.Icc 1 n, B (σ i))

end Audit.A3307s6
