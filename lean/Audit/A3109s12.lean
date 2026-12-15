import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3109s12

noncomputable def expr (r x : ℝ) : ℝ := (1 + r * x) ^ ((1 : ℝ) / r)

def claim_1 : Prop := ∀ x r₁ r₂ : ℝ, 0 ≤ x → x ≤ 1 → -1 ≤ r₁ → r₁ < 0 → -1 ≤ r₂ → r₂ < 0 → 0 ≤ 1 + r₁ * x → 0 ≤ 1 + r₂ * x → r₁ ≤ r₂ → expr r₂ x ≤ expr r₁ x

end Audit.A3109s12
