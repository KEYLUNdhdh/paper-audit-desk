import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3924s1

def claim_1 : Prop :=
  ∀ (l₀ l₁ l₂ l₃ l₄ l₅ : ℝ),
  l₀ ≥ 0 → l₁ ≥ 0 → l₂ ≥ 0 → l₃ ≥ 0 → l₄ ≥ 0 → l₅ ≥ 0 →
  l₀ - l₃ = l₁ - l₄ → l₁ - l₄ = l₂ - l₅ →
  l₀ - l₃ = l₁ - l₄ ∧ l₀ - l₃ = l₂ - l₅

end Audit.A3924s1
