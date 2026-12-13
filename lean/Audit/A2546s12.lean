import Mathlib

set_option autoImplicit false

namespace Audit.A2546s12

def claim_1 : Prop :=
  ∃ D : ℕ, ∀ m k : ℕ, IsPrimePow k → m = 4 * k →
    D ≤ Nat.choose m 2 - 1 →
    (1.203 : ℝ) ^ Real.sqrt ((Nat.choose m 2 - 1 : ℕ) : ℝ) <
      ((1 / 2 : ℝ) * (Nat.choose m (m / 2) : ℝ)) /
        (2 * (Nat.choose (m - 1) (m / 4 - 1) : ℝ))

end Audit.A2546s12
