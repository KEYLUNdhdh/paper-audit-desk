import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s4

def DerivedFrom {Ω : Type} (p : Ω → ℝ) (R : Ω → ℝ) (A : Ω → Bool) : Prop :=
  ∃ f : ℝ → Bool → ℝ, ∀ ω, p ω = f (R ω) (A ω)

noncomputable def ExpectedLoss {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (loss : Bool → Bool → ℝ) (Y : Ω → Bool) (p : Ω → ℝ) : ℝ :=
  ∫ ω, (p ω * loss true (Y ω) + (1 - p ω) * loss false (Y ω)) ∂μ

def claim_1 : Prop :=
  ∀ (Ω ι : Type) [MeasurableSpace Ω] [MeasurableSpace ι]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X : Ω → ι) (A : Ω → Bool) (Y : Ω → Bool) (R : Ω → ℝ),
    Measurable X → Measurable A → Measurable Y → Measurable R →
    (∀ r : Ω → ℝ, (∃ f : ι → Bool → ℝ, ∀ ω, r ω = f (X ω) (A ω)) →
      (∫ ω, ((if Y ω then (1 : ℝ) else 0) - R ω) ^ 2 ∂μ) ≤
        ∫ ω, ((if Y ω then (1 : ℝ) else 0) - r ω) ^ 2 ∂μ) →
    ∀ (loss : Bool → Bool → ℝ) (C : (Ω → ℝ) → Prop),
    (∀ p q : Ω → ℝ,
      μ.map (fun ω => (Y ω, A ω, p ω)) = μ.map (fun ω => (Y ω, A ω, q ω)) →
      (C p ↔ C q)) →
    ∃ p : Ω → ℝ,
      Measurable p ∧
      (∀ ω, p ω ∈ Set.Icc (0 : ℝ) 1) ∧
      DerivedFrom p R A ∧
      ∀ q : Ω → ℝ,
        Measurable q →
        (∀ ω, q ω ∈ Set.Icc (0 : ℝ) 1) →
        C q →
        ExpectedLoss μ loss Y p ≤ ExpectedLoss μ loss Y q

end Audit.A3504s4
