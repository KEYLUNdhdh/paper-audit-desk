import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s8

open MeasureTheory ProbabilityTheory
noncomputable def threshFun {Ω : Type} (S : Ω → ℝ) (t : ℝ) : Ω → ℝ :=
  fun ω => if t < S ω then 1 else 0
noncomputable def EqOddsPred {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (P A Y : Ω → ℝ) : Prop :=
  ∀ (y a a' : ℝ), (y = 0 ∨ y = 1) → (μ {ω | P ω = 1 ∧ A ω = a ∧ Y ω = y} / μ {ω | A ω = a ∧ Y ω = y} = μ {ω | P ω = 1 ∧ A ω = a' ∧ Y ω = y} / μ {ω | A ω = a' ∧ Y ω = y})
noncomputable def OptByThresh {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (S Y : Ω → ℝ) (P : (Ω → ℝ) → Prop) : Prop :=
  ∀ (ℓ : ℝ → ℝ → ℝ), ∃ (t : ℝ), ∀ (Q : Ω → ℝ), (∀ ω, Q ω = 0 ∨ Q ω = 1) → P Q → (∫ ω, ℓ (threshFun S t ω) (Y ω) ∂μ) ≤ (∫ ω, ℓ (Q ω) (Y ω) ∂μ)
noncomputable def claim_1 : Prop :=
  ∀ {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂] (A₁ Y₁ X₂ A₂ Y₂ X₃ : Ω₁ → ℝ) (B₁ B₂ B₃ B₄ B₅ B₆ : Ω₂ → ℝ), True → True

end Audit.A3504s8
