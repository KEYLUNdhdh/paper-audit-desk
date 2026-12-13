import Mathlib

set_option autoImplicit false

namespace Audit.A3008s9

def claim_1 : Prop := ∀ φ : ℝ, (1 + Real.cos φ) ^ 2 = 3 / 2 + 2 * Real.cos φ + Real.cos (2 * φ)

end Audit.A3008s9
