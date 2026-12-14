import Mathlib

set_option autoImplicit false

namespace Audit.A3319s6

def claim_1 : Prop :=
  ∀ n i : ℕ,
    n ≥ 1 →
    1 ≤ i →
    i ≤ ⌈(n : ℝ) ^ (1/3 : ℝ)⌉₊ →
    let K := ⌈(n : ℝ) ^ (2/3 : ℝ)⌉₊
    Nat.choose (n + K - 4) (i * K - 2) ≤ 2 ^ (n + K - 4)

end Audit.A3319s6
