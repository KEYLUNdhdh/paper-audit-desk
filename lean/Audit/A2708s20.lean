import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2708s20

def claim_1 : Prop :=
  ∀ (n k ℓ Δ : ℕ) (α αt μ : ℝ),
    2 ≤ ℓ →
    0 < α →
    α ≤ 1 →
    α ≤ αt →
    αt ≤ 1 →
    1 ≤ k →
    (k : ℝ) ≤ α / 16 * (n : ℝ) / Real.log (n : ℝ) →
    (Δ : ℝ) = (Nat.ceil (4 / α ^ (ℓ - 1) * (n : ℝ) / (k : ℝ)) : ℝ) →
    μ = (Δ : ℝ) * αt ^ ℓ / 2 →
    μ ≥ 2 * αt * (n : ℝ) / (k : ℝ)

end Audit.A2708s20
