import Mathlib

set_option autoImplicit false

namespace Audit.A2708s22

def claim_1 : Prop :=
  ∀ (C n ℓ Δ : ℝ),
    0 ≤ C →
    0 < n →
    0 < ℓ →
    0 ≤ Δ →
    (1 - C / n) ^ (ℓ * Δ) > Real.exp (-2 * ℓ * Δ * C / n)

end Audit.A2708s22
