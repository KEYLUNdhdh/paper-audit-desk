import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s17

def claim_1 : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → (n : ℝ) / 2 ≤ (m : ℝ) →
    ∀ (G : SimpleGraph (Fin n)), Nat.card G.edgeSet = m →
      ∀ (σ : Fin n → ℝ) (E : ℝ), E = ∑ i, σ i →
        E ≤ 2 * (m : ℝ) / (n : ℝ) +
            Real.sqrt (((n : ℝ) - 1) * (2 * (m : ℝ) - (2 * (m : ℝ) / (n : ℝ)) ^ 2)) ∧
        E ≤ ((n : ℝ) / 2) * (1 + Real.sqrt (n : ℝ))

end Audit.A3672s17
