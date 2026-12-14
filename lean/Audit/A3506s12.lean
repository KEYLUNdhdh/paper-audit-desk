import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s12

def claim_1 : Prop :=
  ∀ (d Δ p pᵢ : ℝ),
    0 < d → d ≤ Δ → 0 < Δ → 0 < p → pᵢ ≥ p / d → pᵢ ≥ p / Δ

end Audit.A3506s12
