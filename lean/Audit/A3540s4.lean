import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s4

def spoPlusLossBinary (ĉ c : ℝ) : ℝ :=
  max 0 (1 - 2 * c * ĉ)

def claim_1 : Prop :=
  ∀ (ĉ c : ℝ), c = -1 ∨ c = 1 →
    spoPlusLossBinary ĉ c = max 0 (1 - 2 * c * ĉ)

end Audit.A3540s4
