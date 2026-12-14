import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s11

noncomputable def covReal {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - ∫ u, X u ∂μ) * (Y ω - ∫ u, Y u ∂μ) ∂μ
def claim_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (m l t : ℕ) (G : Finset (Finset (Fin m))) (a : ℝ) (η : Fin t → Ω → ℝ),
    t * l ≤ m →
    1 ≤ t →
    G ⊆ (Finset.univ : Finset (Fin m)).powersetCard l →
    a = (G.card : ℝ) / (Nat.choose m l : ℝ) →
    (∀ i, ∫ ω, η i ω ∂μ = a) →
    ∀ i j : Fin t, i ≠ j →
      |covReal μ (η i) (η j)| ≤ a * (1 - a) / ((t : ℝ) - 1)

end Audit.A3526s11
