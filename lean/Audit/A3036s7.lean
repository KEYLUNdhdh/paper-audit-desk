import Mathlib

set_option autoImplicit false

namespace Audit.A3036s7

def claim_1 : Prop :=
  ∀ {α : Type} (G : SimpleGraph α), G.Connected →
    ∀ (f : ℕ → ℝ) (N₀ E₀ : ℝ) (n : ℕ), 0 < n →
      (∀ m : ℕ, 0 < m → m ≤ n →
        f m = 6 * f (m - 1) - 2 * (3 : ℝ) ^ (m - 1) * N₀ * E₀ +
          (5 * (3 : ℝ) ^ (2 * m - 2) + (3 : ℝ) ^ (m - 1)) * E₀ ^ 2) →
      f n = (6 : ℝ) ^ n * f 0 +
        (2 * (3 : ℝ) ^ (n - 1) - 4 * (6 : ℝ) ^ (n - 1)) * N₀ * E₀ +
        (5 * (3 : ℝ) ^ (2 * n - 1) - 8 * (6 : ℝ) ^ (n - 1) -
          (3 : ℝ) ^ (n - 1)) * E₀ ^ 2

end Audit.A3036s7
