import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s6

def claim_1 : Prop :=
  ∀ k : ℕ,
    1 ≤ k →
      let a : ℝ := 1 / ((2 ^ (k - 1) + 1 : ℕ) : ℝ)
      1 / (1 + 2 * (1 - a) / a) =
        (1 / ((2 ^ k + 1 : ℕ) : ℝ)) ∧
      1 / (1 + 2 * (1 - a) / a) =
        (1 / ((2 ^ (k + 1 - 1) + 1 : ℕ) : ℝ))

end Audit.A2974s6
