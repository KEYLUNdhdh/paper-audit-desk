import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s18

def claim_1 : Prop :=
  ∀ n Δ ε δ : ℝ,
    0 < ε ∧ 0 < n ∧ 1 < Δ ∧ 0 < δ ∧
      n ^ ε ≤ Δ ∧ Δ ≤ n / Real.log n →
      let p : ℝ := δ * Δ * Real.log n / n
      let k : ℕ := Nat.ceil (n / (Δ - 1))
      p * k ≥ δ * Real.log n

end Audit.A3506s18
