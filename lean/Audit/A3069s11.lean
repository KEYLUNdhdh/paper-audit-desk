import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3069s11

open scoped Topology
open MeasureTheory Filter

def claim_1 : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A],
    ∀ (μn : ℕ → Measure A) (μ : Measure A),
      (∀ n, IsProbabilityMeasure (μn n)) →
      IsProbabilityMeasure μ →
      (∀ a : A, Tendsto (fun n => μn n {a}) atTop (𝓝 (μ {a}))) →
      ∃ π : ℕ → Measure (A × A),
        (∀ n, IsProbabilityMeasure (π n)) ∧
        (∀ n, Measure.map Prod.fst (π n) = μn n) ∧
        (∀ n, Measure.map Prod.snd (π n) = μ) ∧
        (∀ a b : A, Tendsto (fun n => π n {(a, b)}) atTop
          (𝓝 (if a = b then μ {a} else 0)))

end Audit.A3069s11
