import Mathlib

set_option autoImplicit false

namespace Audit.A3319s10

def claim_1 : Prop :=
  ∀ n : ℕ, n ≥ 1 →
    ⌈(n : ℝ) ^ (1/3 : ℝ)⌉₊ * ⌈(n : ℝ) ^ (2/3 : ℝ)⌉₊ ≥ n

end Audit.A3319s10
