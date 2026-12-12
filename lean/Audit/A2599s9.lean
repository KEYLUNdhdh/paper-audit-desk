import Mathlib

set_option autoImplicit false

namespace Audit.A2599s9

def condReIntegral (𝕜 : Type*) [RCLike 𝕜] (Ω : Type*) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (ρ : Ω → ℝ) (f g : Ω → 𝕜) (A a : 𝕜) : Prop :=
  0 ≤ MeasureTheory.integral μ fun s => ρ s * RCLike.re ((A * g s - f s) * (star (f s) - star a * star (g s)))

def condNormIntegral (𝕜 : Type*) [RCLike 𝕜] (Ω : Type*) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (ρ : Ω → ℝ) (f g : Ω → 𝕜) (A a : 𝕜) : Prop :=
  (MeasureTheory.integral μ fun s => ρ s * ‖f s - ((a + A) / 2) * g s‖ ^ 2) ≤
    (1 / 4 : ℝ) * ‖A - a‖ ^ 2 * (MeasureTheory.integral μ fun s => ρ s * ‖g s‖ ^ 2)

def inequalityConclusion (𝕜 : Type*) [RCLike 𝕜] (Ω : Type*) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (ρ : Ω → ℝ) (f g : Ω → 𝕜) (A a : 𝕜) : Prop :=
  0 ≤ (MeasureTheory.integral μ fun s => ρ s * ‖f s‖ ^ 2) *
        (MeasureTheory.integral μ fun s => ρ s * ‖g s‖ ^ 2) -
      ‖(MeasureTheory.integral μ fun s => algebraMap ℝ 𝕜 (ρ s) * f s * star (g s))‖ ^ 2 ∧
    ((MeasureTheory.integral μ fun s => ρ s * ‖f s‖ ^ 2) *
        (MeasureTheory.integral μ fun s => ρ s * ‖g s‖ ^ 2) -
      ‖(MeasureTheory.integral μ fun s => algebraMap ℝ 𝕜 (ρ s) * f s * star (g s))‖ ^ 2 ≤
      (1 / 4 : ℝ) * ‖A - a‖ ^ 2 * (MeasureTheory.integral μ fun s => ρ s * ‖g s‖ ^ 2) ^ 2)

def claim_1 : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜] (Ω : Type*) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (ρ : Ω → ℝ),
    Measurable ρ → (∀ s, 0 ≤ ρ s) →
    ∀ (f g : Ω → 𝕜) (A a : 𝕜),
      MeasureTheory.MemLp f 2 (μ.withDensity fun s => ENNReal.ofReal (ρ s)) →
      MeasureTheory.MemLp g 2 (μ.withDensity fun s => ENNReal.ofReal (ρ s)) →
      ((condReIntegral 𝕜 Ω μ ρ f g A a ↔ condNormIntegral 𝕜 Ω μ ρ f g A a) ∧
        ((condReIntegral 𝕜 Ω μ ρ f g A a ∨ condNormIntegral 𝕜 Ω μ ρ f g A a) →
          inequalityConclusion 𝕜 Ω μ ρ f g A a))

end Audit.A2599s9
