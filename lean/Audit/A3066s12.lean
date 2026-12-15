import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s12

structure FeasibleSetting where
  h₁ : ℝ → ℝ
  h₂ : ℝ → ℝ
  trivial₂ : ℝ → ℝ
  cost : (ℝ → ℝ) → ℝ
  calibrated₁ : Prop
  calibrated₂ : Prop
  cost₁ : ℝ
  cost₂ : ℝ
  trivialCost₂ : ℝ
  outputExists : Prop

def claim_1 : Prop :=
  ∀ s : FeasibleSetting,
    s.calibrated₁ ∧ s.calibrated₂ →
      (s.cost₁ ≤ s.trivialCost₂ ↔
        s.outputExists ∧ s.cost s.h₁ = s.cost s.h₂)

end Audit.A3066s12
