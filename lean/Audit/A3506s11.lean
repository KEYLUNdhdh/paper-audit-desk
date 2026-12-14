import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s11

def claim_1 : Prop :=
  ∀ (d : ℕ) (p pᵢ : ℝ),
    0 < d → 0 < p → p < 1 → 0 < pᵢ → pᵢ < 1 →
    (1 - pᵢ) ^ d = 1 - p → pᵢ ≥ p / d

end Audit.A3506s11
