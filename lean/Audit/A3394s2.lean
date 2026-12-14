import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s2

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (n m : ℕ),
    n = 2 * m → 0 < n →
    Fintype.card K = (2 ^ m) ^ 2 →
    ∀ b : K, b ≠ 0 →
    (Fintype.card {x : K // x ^ (2 ^ m + 1) = 1 ∧
      x ^ 2 + b * x + 1 / b ^ (2 ^ m - 1) = 0} = 2 ↔
    (∑ i ∈ Finset.range m, (1 / b ^ (2 ^ m + 1)) ^ (2 ^ i)) = 1)

end Audit.A3394s2
