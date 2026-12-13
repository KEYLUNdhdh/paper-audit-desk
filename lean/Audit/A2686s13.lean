import Mathlib

set_option autoImplicit false

namespace Audit.A2686s13

def claim_1 : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    let m : ℝ := (2 ^ 24 : ℝ) * (q ^ 2)
    let a : ℝ := (q - 1) * m - (q ^ 3) - 1
    a * (a - ((q ^ 3) + 1)) / 8 ≥ m ^ 2 / (64 * q)

end Audit.A2686s13
