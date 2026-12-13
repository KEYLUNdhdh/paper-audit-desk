import Mathlib

set_option autoImplicit false

namespace Audit.A2599s12

def InLrho2 (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (ρ : Ω → ℝ) (f : Ω → ℝ) : Prop :=
  MeasureTheory.AEStronglyMeasurable f μ ∧ (∫⁻ s, ENNReal.ofReal (ρ s * |f s| ^ 2) ∂μ) < ⊤

def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (ρ : Ω → ℝ),
    Measurable ρ → (∀ s, 0 ≤ ρ s) → ∀ (f g : Ω → ℝ) (a A : ℝ), a < A →
      InLrho2 Ω μ ρ f → InLrho2 Ω μ ρ g →
      (((∀ᵐ s ∂μ, a * g s ≤ f s ∧ f s ≤ A * g s) →
        0 ≤ ∫ s, (A * g s - f s) * (f s - a * g s) * ρ s ∂μ) ∧
       ((∀ᵐ s ∂μ, a * g s ≤ f s ∧ f s ≤ A * g s) →
        0 ≤ ∫ s, (A * g s - f s) * (f s - a * g s) ∂μ))

end Audit.A2599s12
