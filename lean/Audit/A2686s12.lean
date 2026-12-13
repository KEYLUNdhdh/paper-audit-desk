import Mathlib

set_option autoImplicit false

namespace Audit.A2686s12

def claim_1 : Prop :=
  ∀ t : ℕ, 0 < t →
    (t.factorial : ℝ) ≥ (t / Real.exp 1) ^ t

end Audit.A2686s12
