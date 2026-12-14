import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s3

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (n m p : ℕ),
    n = 2 * m → 0 < n → Nat.Prime p → p % 2 = 1 →
    Fintype.card K = (p ^ m) ^ 2 →
    ∀ b : K, b ≠ 0 →
    (Fintype.card {x : K // x ^ (p ^ m + 1) = 1 ∧
      x ^ 2 + b * x + 1 / b ^ (p ^ m - 1) = 0} = 2 ↔
    ¬ ∃ y : K, y ≠ 0 ∧ y * y = (b ^ (p ^ m + 1) - 4) / b ^ (p ^ m + 1))

end Audit.A3394s3
