import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s18

open ProbabilityTheory MeasureTheory
def claim_1 : Prop :=
  ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∃ a : Fin n → Fin n → Ω → ℝ,
      (∀ i j ω, a j i ω = a i j ω) ∧
      (∀ i ω, a i i ω = 0) ∧
      (∀ i j ω, a i j ω = 0 ∨ a i j ω = 1) ∧
      (∀ i j, Measurable (a i j)) ∧
      iIndepFun (fun p : {p : Fin n × Fin n // p.1 < p.2} => fun ω => a p.1.1 p.1.2 ω) μ

end Audit.A3672s18
