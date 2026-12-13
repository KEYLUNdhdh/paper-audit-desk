import Mathlib

set_option autoImplicit false

namespace Audit.A2599s11

open MeasureTheory

def claim_1 : Prop :=
  ∀ (𝕂 : Type) [RCLike 𝕂] (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ρ : Ω → ℝ),
    Measurable ρ → (∀ s, 0 ≤ ρ s) → (∀ s, ρ s = 1) →
    ∀ (a A : 𝕂) (f g : Ω → 𝕂),
      MemLp f 2 μ → MemLp g 2 μ →
      Integrable (fun s => ‖f s‖ ^ 2) μ →
      Integrable (fun s => ‖g s‖ ^ 2) μ →
      Integrable (fun s => f s * star (g s)) μ →
      Integrable (fun s => RCLike.re ((A * g s - f s) * (star (f s) - star a * star (g s)))) μ →
      ((0 ≤ ∫ s, RCLike.re ((A * g s - f s) * (star (f s) - star a * star (g s))) ∂μ) ↔
        (∫ s, ‖f s - (a + A) / 2 * g s‖ ^ 2 ∂μ ≤ 1 / 4 * ‖A - a‖ ^ 2 * ∫ s, ‖g s‖ ^ 2 ∂μ)) ∧
      ((0 ≤ ∫ s, RCLike.re ((A * g s - f s) * (star (f s) - star a * star (g s))) ∂μ) →
        (0 ≤ (∫ s, ‖f s‖ ^ 2 ∂μ) * (∫ s, ‖g s‖ ^ 2 ∂μ) -
              ‖∫ s, f s * star (g s) ∂μ‖ ^ 2 ∧
          (∫ s, ‖f s‖ ^ 2 ∂μ) * (∫ s, ‖g s‖ ^ 2 ∂μ) -
              ‖∫ s, f s * star (g s) ∂μ‖ ^ 2 ≤
            1 / 4 * ‖A - a‖ ^ 2 * (∫ s, ‖g s‖ ^ 2 ∂μ) ^ 2))

end Audit.A2599s11
