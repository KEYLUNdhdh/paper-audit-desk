import Mathlib

set_option autoImplicit false

namespace Audit.A3109s9

noncomputable def exp_r (x r : ℝ) : ℝ :=
  (1 + r * x) ^ (1 / r)

noncomputable def claim_1 : Prop :=
  ∀ x : ℝ, x > 0 →
    ∀ r₁ r₂ : ℝ,
      0 < r₁ ∧ r₁ ≤ r₂ ∧ r₂ ≤ 1 →
        exp_r x r₂ ≤ exp_r x r₁

end Audit.A3109s9
