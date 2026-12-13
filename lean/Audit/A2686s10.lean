import Mathlib

set_option autoImplicit false

namespace Audit.A2686s10

def claim_1 : Prop :=
  ∀ x y : ℕ, 1 ≤ y → y ≤ x →
    (Nat.choose x y : ℝ) ≤ (4 * (x : ℝ) / (y : ℝ)) ^ y

end Audit.A2686s10
