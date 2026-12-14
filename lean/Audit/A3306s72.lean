import Mathlib

set_option autoImplicit false

namespace Audit.A3306s72

def claim_1 : Prop :=
  ∃ Delta : ℂ → ℕ → ℂ,
    (∀ x : ℂ, Delta x 0 = 1) ∧
    (∀ x : ℂ, ∀ k : ℕ,
      Delta x (k + 1) =
        (x + 1) * (2 * x + 1) * Delta (x + 1) k - x ^ 2 * Delta x k) ∧
    (∀ x : ℂ, Delta x 1 = x ^ 2 + 3 * x + 1) ∧
    (∀ x : ℂ, Delta x 2 = x ^ 4 + 10 * x ^ 3 + 25 * x ^ 2 + 20 * x + 5) ∧
    (∀ x : ℂ,
      Delta x 3 =
        x ^ 6 + 21 * x ^ 5 + 140 * x ^ 4 + 385 * x ^ 3 +
          490 * x ^ 2 + 287 * x + 61)

end Audit.A3306s72
