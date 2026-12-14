import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s36

def claim_1 : Prop :=
  ∀ n m Δ μ : ℝ, ∀ subregular irregular : Prop,
    4 ≤ n → irregular → subregular →
    μ - 2 * m / n > 1 / (n * Δ + 2 * n)

end Audit.A3649s36
