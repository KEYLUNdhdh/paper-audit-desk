import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s10

def claim_1 : Prop :=
  ∀ (n m Δ δ : ℕ) (V : Type) [Fintype V] [DecidableEq V] (d : V → ℕ),
    n ≥ 4 → m ≥ 1 → Δ ≥ 1 → δ ≥ 0 →
    Δ - δ ≥ 2 →
    Fintype.card V = n →
    (∀ u : V, d u ≤ Δ) ∧ (∃ u : V, d u = Δ) →
    (∀ u : V, δ ≤ d u) ∧ (∃ u : V, d u = δ) →
    (∑ u : V, (d u : ℝ)) = 2 * (m : ℝ) →
    (∑ u : V, ((d u : ℝ) - 2 * (m : ℝ) / (n : ℝ)) ^ 2) ≥ 2 ∧
    (2 : ℝ) > 2 * (m : ℝ) / ((m : ℝ) + (n : ℝ)) +
      (n : ℝ) / (4 * ((m : ℝ) + (n : ℝ)) ^ 2)

end Audit.A3649s10
