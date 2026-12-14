import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s7

def claim_1 : Prop :=
  ∀ {F : Type} (f g : F → ℝ) (mu : ℝ),
    0 < mu →
    mu < 1 / 4 →
    ∀ xi : F,
      f xi ≤ g xi ^ (1 / (4 * mu))

end Audit.A3562s7
