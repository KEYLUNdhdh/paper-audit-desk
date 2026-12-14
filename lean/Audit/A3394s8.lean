import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s8

def deltaF {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (a b : K) : ℕ :=
  Fintype.card {x : K // F (x + a) - F x = b}
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (m k p : ℕ),
    0 < m → 0 < k → Nat.Prime p → p % 2 = 1 →
    Nat.gcd k (p ^ m + 1) = 1 → (p ^ m) % 3 = 2 →
    Fintype.card K = (p ^ m) ^ 2 →
    ∀ (b w : K), w ^ 3 = 1 → w ≠ 1 →
    b ^ (p ^ m + 1) - 4 = w ^ 2 * b ^ (p ^ m - 1) →
    let F : K → K := fun x => x ^ (k * (p ^ m - 1))
    deltaF F 1 b ≠ 2

end Audit.A3394s8
