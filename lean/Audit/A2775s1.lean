import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2775s1

noncomputable def momentNorm {Ω : Type} {m : MeasurableSpace Ω} (μ : @MeasureTheory.Measure Ω m) (p : ℝ) (X : Ω → ℝ) : ℝ :=
  (MeasureTheory.integral μ (fun ω => |X ω| ^ p)) ^ (p⁻¹)
noncomputable def mixCoeff {Ω : Type} {m : MeasurableSpace Ω} (μ : @MeasureTheory.Measure Ω m) (mG mH : MeasurableSpace Ω) : ℝ :=
  ⨆ A : {A : Set Ω // @MeasurableSet Ω mG A}, ⨆ B : {B : Set Ω // @MeasurableSet Ω mH B}, |(μ (A.1 ∩ B.1)).toReal - (μ A.1).toReal * (μ B.1).toReal|
def claim_1 : Prop :=
  ∀ (Ω : Type) [mF : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (mG mH : MeasurableSpace Ω),
    @MeasureTheory.IsProbabilityMeasure Ω mF μ →
    (∀ s : Set Ω, @MeasurableSet Ω mG s → MeasurableSet s) →
    (∀ s : Set Ω, @MeasurableSet Ω mH s → MeasurableSet s) →
    ∀ (p q : ℝ), 1 < p → 1 < q → p⁻¹ + q⁻¹ < 1 →
    ∀ (X Y : Ω → ℝ),
      (∀ s : Set ℝ, MeasurableSet s → @MeasurableSet Ω mG (X ⁻¹' s)) →
      (∀ s : Set ℝ, MeasurableSet s → @MeasurableSet Ω mH (Y ⁻¹' s)) →
      MeasureTheory.Integrable (fun ω => |X ω| ^ p) μ →
      MeasureTheory.Integrable (fun ω => |Y ω| ^ q) μ →
      |(MeasureTheory.integral μ (fun ω => X ω * Y ω)) - (MeasureTheory.integral μ X) * (MeasureTheory.integral μ Y)| ≤ 8 * @momentNorm Ω mF μ p X * @momentNorm Ω mF μ q Y * (@mixCoeff Ω mF μ mG mH) ^ (1 - p⁻¹ - q⁻¹)

end Audit.A2775s1
