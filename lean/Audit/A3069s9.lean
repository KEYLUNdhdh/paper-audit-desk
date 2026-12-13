import Mathlib

set_option autoImplicit false

namespace Audit.A3069s9

noncomputable def weightedHausdorffMeasure (X : Type*) [MetricSpace X] (s δ : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ E : ℕ → Set X, ∃ c : ℕ → ℝ,
    (∀ n, 0 < c n) ∧
    (∀ n, Metric.diam (E n) < δ) ∧
    (∀ x : X, 1 ≤ ∑' n, c n * (E n).indicator (fun _ => (1 : ℝ)) x) ∧
    r = ∑' n, c n * (Metric.diam (E n)) ^ s}

def claim_1 : Prop :=
  ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (s δ : ℝ), 0 ≤ s → 0 < δ →
    ∃ μ : MeasureTheory.Measure X,
      μ Set.univ = ENNReal.ofReal (weightedHausdorffMeasure X s δ) ∧
      ∀ E : Set X, Metric.diam E < δ →
        μ E ≤ ENNReal.ofReal ((Metric.diam E) ^ s)

end Audit.A3069s9
