import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s10

def claim_1 : Prop :=
  ∀ (n : ℕ) (a Δ p : ℝ),
    0 < a → a < 1 → 0 < (n : ℝ) → 0 < Δ → 0 < p →
    a * (n : ℝ) * p ≥ 3 * Δ + 5 * Real.log (n : ℝ) →
    Real.exp (-((a * (n : ℝ) * p - Δ) ^ 2) / (2 * a * (n : ℝ) * p)) <
      Real.exp (-(2 * a * (n : ℝ) * p / 9)) ∧
    (n : ℝ) * Real.exp (-(2 * a * (n : ℝ) * p / 9)) < 1

end Audit.A3506s10
