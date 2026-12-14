import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s1

noncomputable def NonAtomic {V : Type*} [MeasurableSpace V] (μ : MeasureTheory.Measure V) : Prop :=
  ∀ A : Set V, MeasurableSet A → μ A ≠ 0 →
    ∃ B : Set V, B ⊆ A ∧ MeasurableSet B ∧ μ B ≠ 0 ∧ μ B < μ A

noncomputable def edgeDensity {V : Type*} [MeasurableSpace V] {h : ℕ}
    (μ : MeasureTheory.Measure V) (E : Set (Fin h → V)) (W : Fin h → Set V) : ℝ :=
  ((MeasureTheory.Measure.pi (fun _ : Fin h => μ))
    {v : Fin h → V | (∀ i, v i ∈ W i) ∧ v ∈ E}).toReal /
      ∏ i, (μ (W i)).toReal

noncomputable def Superregular {V : Type*} [MeasurableSpace V] {h : ℕ}
    (μ : MeasureTheory.Measure V) (E : Set (Fin h → V)) (γ δ : ℝ)
    (X : Fin h → Set V) : Prop :=
  ∀ Y : Fin h → Set V, (∀ i, Y i ⊆ X i) →
    (∏ i, (μ (Y i)).toReal) ≥ γ * ∏ i, (μ (X i)).toReal →
      edgeDensity μ E Y ≥ δ

noncomputable def claim_1 : Prop :=
  ∀ {V : Type*} [MeasurableSpace V] (μ : MeasureTheory.Measure V)
    [MeasureTheory.IsFiniteMeasure μ], NonAtomic μ →
  ∀ (h : ℕ) (E : Set (Fin h → V)),
    (∀ v : Fin h → V, v ∈ E → Function.Injective v) →
    MeasurableSet {v : Fin h → V | v ∈ E} →
  ∀ (δ γ c : ℝ) (W : Fin h → Set V),
    (∀ i, MeasurableSet (W i)) →
    edgeDensity μ E W = c →
    ¬ Superregular μ E δ γ W →
    ∃ Z : Fin h → Set V, (∀ i, Z i ⊆ W i) ∧
      (∏ i, (μ (Z i)).toReal) ≥ (δ * γ / 2 ^ h) * ∏ i, (μ (W i)).toReal ∧
      edgeDensity μ E Z ≥ c + (c - 2 * δ) * γ / (1 - γ)

end Audit.A3555s1
