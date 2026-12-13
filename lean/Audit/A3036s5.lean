import Mathlib

set_option autoImplicit false

namespace Audit.A3036s5

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∀ (n : ℕ) (K : ℕ → ℝ),
      ((0 < n → K n = 2 * K (n - 1) - (Nat.card V : ℝ) / 3 +
          ((5 : ℝ) ^ (n - 1) + 1) / 6 * (Nat.card ↥G.edgeSet : ℝ)) ∧
        K n = (2 : ℝ) ^ n * K 0 + (1 - (2 : ℝ) ^ n) / 3 * (Nat.card V : ℝ) +
          (5 * (3 : ℝ) ^ n - (2 : ℝ) ^ (n + 2) - 1) / 6 *
            (Nat.card ↥G.edgeSet : ℝ))

end Audit.A3036s5
