import Mathlib

set_option autoImplicit false

namespace Audit.A3069s7

noncomputable def diamPowC (X : Type*) [MetricSpace X] (s : ℝ) (E : Set X) : ENNReal :=
  if E = ∅ then 0 else ENNReal.ofReal ((Metric.diam E) ^ s)

noncomputable def hausdorffPrefC (X : Type*) [MetricSpace X] (s ε : ℝ) : ENNReal :=
  sInf {t : ENNReal | ∃ E : ℕ → Set X, (⋃ n, E n) = Set.univ ∧ (∀ n, Metric.diam (E n) < ε) ∧ ∑' n, diamPowC X s (E n) = t}

def claim_1 : Prop :=
  ∀ (X : Type*) [MetricSpace X] [CompactSpace X],
    ∀ (s δ : ℝ), 0 ≤ s → 0 < δ →
    ∀ (N : ℕ), 0 < N →
    ∀ (a : Fin N → ℕ), (∀ n, 0 < a n) →
    ∀ (m : ℕ), 0 < m →
    ∀ (r : Fin N → ℝ), (∀ n, 0 ≤ r n) → (∀ n, r n < δ) →
    ∀ (x : Fin N → X),
      (Set.univ : Set X) =
        {y | m ≤ ∑ n, Set.indicator (Metric.ball (x n) (r n)) (fun _ => a n) y} →
      hausdorffPrefC X s (6 * δ) ≤
        ENNReal.ofReal ((m : ℝ)⁻¹ * (6 : ℝ) ^ s * ∑ n, (a n : ℝ) * (r n) ^ s)

end Audit.A3069s7
