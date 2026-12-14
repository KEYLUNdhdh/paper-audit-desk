import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s48

def claim_1 : Prop :=
  ∀ (n k r d : Nat),
    (n - k : Int) = (n : Int) - (k : Int) ∧
    ((k : Real) / (r : Real) ≤ (n : Real) - (k : Real)) ∧
    ((d : Real) - 1 ≤ (n : Real) - (k : Real)) ∧
    (⌈ (k : Real) / (r : Real) ⌉₊ + d - 2 = ⌈ (k : Real) / (r : Real) ⌉₊ + d - 2)

end Audit.A3759s48
