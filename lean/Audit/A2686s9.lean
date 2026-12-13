import Mathlib

set_option autoImplicit false

namespace Audit.A2686s9

def claim_1 : Prop :=
  ∀ q : Nat, Nat.Prime q → 2 ≤ q →
    ∀ n : Nat, n = q ^ 2 * (q ^ 2 - q + 1) →
      (n : ℝ) ≥ (q : ℝ) ^ 4 / 2 + (q : ℝ)

end Audit.A2686s9
