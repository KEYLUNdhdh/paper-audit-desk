import Mathlib

set_option autoImplicit false

namespace Audit.A2708s25

def claim_1 : Prop :=
  ∀ (n ℓ B jmax : ℕ) (δ α A β : ℝ) (M : ℕ → ℝ),
    2 ≤ ℓ →
    0 < δ →
    α = δ / 4 →
    A = 5 / α ^ (ℓ - 1) →
    (B : ℝ) = (Nat.ceil (2 * A * (ℓ : ℝ) ^ 2 / δ) : ℝ) →
    β = α * Real.exp (-2 * (ℓ : ℝ) * (B : ℝ)) / (2 * (B : ℝ)) →
    0 < β →
    jmax = Nat.ceil (1 / β) →
    (∀ j : ℕ, j ≤ jmax → β * (n : ℝ) ≤ M (B ^ j)) →
    (∑ j ∈ Finset.range (jmax + 1), M (B ^ j)) ≤ (n : ℝ) →
    False

end Audit.A2708s25
