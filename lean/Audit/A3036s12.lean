import Mathlib

set_option autoImplicit false

namespace Audit.A3036s12

def claim_1 : Prop :=
  ∀ (n : ℕ) (N₀ E₀ : ℚ) (N : ℕ → ℚ) (m₁ m₂ : ℕ → ℚ),
    1 ≤ n →
    (∀ k : ℕ, N k = N₀ + ((3 : ℚ) ^ k - 1) / 2 * E₀) →
    (m₁ n = N n - (2 * N (n - 1) - m₂ (n - 1)) ∧
      N n - (2 * N (n - 1) - m₂ (n - 1)) =
        ((3 : ℚ) ^ (n - 1) + 1) / 2 * E₀ - N₀ + m₂ (n - 1))

end Audit.A3036s12
