import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s1

def tr2 (m : ℕ) (K : Type*) [Field K] (x : K) : K :=
  ∑ i ∈ Finset.range m, x ^ (2 ^ i)
def claim_1 : Prop :=
  ∀ (m : ℕ) (K : Type*) [Field K] [Fintype K], Fintype.card K = 2 ^ m →
  ∀ a b : K, a ≠ 0 →
    (Nat.card {x : K // x ^ 2 + a * x + b = 0} = 2 ↔ tr2 m K (b / a ^ 2) = 0)

end Audit.A3475s1
