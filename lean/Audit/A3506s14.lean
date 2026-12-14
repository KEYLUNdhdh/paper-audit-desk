import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s14

def claim_1 : Prop :=
  ∀ (n : ℕ) (ϵ δ Δ p : ℝ),
    0 < ϵ → ϵ < 1 → δ = ϵ / 10 → 0 < (n : ℝ) → 0 < Δ →
    p ≥ 40 * Δ * Real.log (n : ℝ) / (ϵ * (n : ℝ)) →
    p / 2 ≥ 2 * Δ * Real.log (δ * (n : ℝ)) / (δ * (n : ℝ))

end Audit.A3506s14
