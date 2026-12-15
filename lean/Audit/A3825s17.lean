import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3825s17

def claim_1 : Prop :=
  ∀ (n : Type*) [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℝ),
    ρ.PosSemidef → σ.PosSemidef →
    ρ.trace = 1 → σ.trace = 1 →
    ∃ (sqrtρ : Matrix n n ℝ),
      sqrtρ * sqrtρ = ρ ∧ sqrtρ.PosSemidef ∧
      (sqrtρ * σ * sqrtρ).trace ^ 2 ≤ 1

end Audit.A3825s17
