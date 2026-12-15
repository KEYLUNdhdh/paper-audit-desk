import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3069s10

noncomputable def hausdorffEps (X : Type*) [PseudoMetricSpace X] (s δ : ℝ) : ENNReal :=
  ⨅ (E : ℕ → Set X), ⨅ _ : (⋃ n, E n = Set.univ) ∧ ∀ n, Metric.ediam (E n) < ENNReal.ofReal δ,
    ∑' n, (Metric.ediam (E n)) ^ s

noncomputable def dimHEps (X : Type*) [PseudoMetricSpace X] (δ : ℝ) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧ 1 ≤ hausdorffEps X s δ}

def claim_1 : Prop :=
  ∀ (c : ℝ), 0 < c → c < 1 →
    ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 < 1 ∧
      ∀ (δ : ℝ), 0 < δ → δ ≤ δ0 →
        (∀ (X : Type*) [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X],
          ∃ μ : MeasureTheory.Measure X,
            MeasureTheory.IsProbabilityMeasure μ ∧
            ∀ E : Set X, Metric.diam E < δ / 6 →
              μ E ≤ ENNReal.ofReal ((Metric.diam E) ^ (c * dimHEps X δ)))

end Audit.A3069s10
