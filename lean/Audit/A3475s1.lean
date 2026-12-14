import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s1

def absTrace {K : Type} [Field K] (m : Nat) (x : K) : K :=
  ∑ i ∈ Finset.range m, x ^ (2 ^ i)
def claim_1 : Prop :=
  ∀ (m : Nat) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Fintype.card K = 2 ^ m →
    ∀ a b : K, a ≠ 0 →
      ((Finset.univ.filter (fun x : K => x ^ 2 + a * x + b = 0)).card = 2 ↔
        absTrace m (b / a ^ 2) = 0)

end Audit.A3475s1
