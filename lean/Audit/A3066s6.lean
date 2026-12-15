import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s6

structure InterpolationSetting where
  h₂ : ℝ → ℝ
  trivial₂ : ℝ → ℝ
  cost : (ℝ → ℝ) → ℝ
  α : ℝ

def interpolated (s : InterpolationSetting) : ℝ → ℝ :=
  fun x => (1 - s.α) * s.h₂ x + s.α * s.trivial₂ x

def claim_1 : Prop :=
  ∀ s : InterpolationSetting,
    0 ≤ s.α ∧ s.α ≤ 1 →
      s.cost (interpolated s) =
        (1 - s.α) * s.cost s.h₂ + s.α * s.cost s.trivial₂

end Audit.A3066s6
