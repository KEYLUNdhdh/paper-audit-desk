import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s10

def MuchSmaller (x y : ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun n => x n / y n) Filter.atTop (nhds 0)
def claim_1 : Prop :=
  ∀ (a : ℝ) (p Δ : ℕ → ℝ), 0 < a → a < 1 →
    (∀ n : ℕ, 2 ≤ n → a * (n : ℝ) * p n ≥ 3 * Δ n + 5 * Real.log (n : ℝ)) →
    (∀ n : ℕ, 2 ≤ n →
      Real.exp (-((a * (n : ℝ) * p n - Δ n) ^ 2) / (2 * a * (n : ℝ) * p n)) <
        Real.exp (-2 * a * (n : ℝ) * p n / 9)) ∧
    MuchSmaller (fun n => Real.exp (-2 * a * (n : ℝ) * p n / 9))
      (fun n => 1 / (n : ℝ))

end Audit.A3506s10
