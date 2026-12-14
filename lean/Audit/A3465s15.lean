import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s15

def claim_1 : Prop :=
  ∀ (n v₂ : ℕ), n ≥ 502 → v₂ ≤ 2 * n - 1 →
    ((n : ℚ) - 1 ≥ (2 * n - 1 : ℚ) / 4 + 250) ∧
    ((2 * n - 1 : ℚ) / 4 + 250 ≥ (v₂ : ℚ) / 4 + 250)

end Audit.A3465s15
