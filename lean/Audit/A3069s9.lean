import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3069s9

noncomputable def lambdaWeighted (X : Type*) [MetricSpace X] (δ s : ℝ) : ℝ :=
  sInf {t : ℝ | ∃ (E : ℕ → Set X) (c : ℕ → ℝ),
    (∀ n, 0 < c n) ∧
    (∀ n, Metric.diam (E n) < δ) ∧
    (∀ x : X, 1 ≤ ∑' n, (E n).indicator (fun _ => c n) x) ∧
    t = ∑' n, c n * (Metric.diam (E n)) ^ s}

def claim_1 : Prop :=
  ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X],
    ∀ (δ s : ℝ), 0 < δ → 0 ≤ s →
    ∃ μ : MeasureTheory.Measure X,
      μ Set.univ = ENNReal.ofReal (lambdaWeighted X δ s) ∧
      ∀ E : Set X, Metric.diam E < δ →
        μ E ≤ ENNReal.ofReal ((Metric.diam E) ^ s)

end Audit.A3069s9
