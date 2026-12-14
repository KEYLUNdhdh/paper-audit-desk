import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s5

def deltaF {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (a b : K) : ℕ :=
  Fintype.card {x : K // F (x + a) - F x = b}
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (m k : ℕ),
    0 < m → 0 < k → Nat.gcd k (2 ^ m + 1) = 1 →
    Fintype.card K = (2 ^ m) ^ 2 →
    ∀ w : K, w ^ 3 = 1 → w ≠ 1 →
    let F : K → K := fun x => x ^ (k * (2 ^ m - 1))
    deltaF F 1 w = 0 ∧ deltaF F 1 (w ^ 2) = 0

end Audit.A3394s5
