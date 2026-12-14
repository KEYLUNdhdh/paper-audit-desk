import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s18

def IsCeiling (k : ℕ) (x : ℝ) : Prop :=
  (k : ℝ) ≥ x ∧ ∀ m : ℕ, m < k → (m : ℝ) < x

def claim_1 : Prop :=
  ∀ (n Δ δ k p : ℝ),
    3 ≤ n ∧ 3 ≤ Δ ∧ 0 < δ ∧
      p = δ * Δ * Real.log n / n ∧
      0 ≤ p ∧ p ≤ 1 ∧
      IsCeiling (Nat.ceil (n / (Δ - 1))) (n / (Δ - 1)) →
      p * Nat.ceil (n / (Δ - 1)) ≥ δ * Real.log n

end Audit.A3506s18
