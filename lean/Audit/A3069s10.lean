import Mathlib

set_option autoImplicit false

namespace Audit.A3069s10

noncomputable def hausdorffApprox (X : Type) [MetricSpace X] (s ε : ℝ) : ℝ :=
  ⨅ (E : ℕ → Set X), ⨅ (_ : ⋃ n, E n = Set.univ), ⨅ (_ : ∀ n, Metric.diam (E n) < ε),
    ∑' n, (Metric.diam (E n)) ^ s

noncomputable def dimH (X : Type) [MetricSpace X] (δ : ℝ) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧ 1 ≤ hausdorffApprox X s δ}

def claim_1 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 →
    ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 < 1 ∧
      ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X],
        ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
          ∃ μ : MeasureTheory.Measure X, μ Set.univ = 1 ∧
            ∀ E : Set X, Metric.diam E < δ / 6 →
              (μ E).toReal ≤ (Metric.diam E) ^ (c * dimH X δ)

end Audit.A3069s10
