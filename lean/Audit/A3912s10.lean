import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s10

def chi3 (k : Int) : Int :=
  if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else -1

def claim_1 : Prop :=
  ∀ q : Nat,
    q ≥ 5 →
    q % 2 = 1 →
    q % 3 = 2 →
    (∏ k ∈ Finset.Icc 2 (q - 2),
      (chi3 k + chi3 (1 - k)) : Int) =
      ((-2 : Int) ^ ((q - 2) / 3))

end Audit.A3912s10
