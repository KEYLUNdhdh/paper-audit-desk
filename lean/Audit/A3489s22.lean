import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s22

def claim_1 : Prop :=
  ∀ N : Nat, N % 2 = 1 →
    2 ^ (N - 3) + 2 ^ ((N - 1) / 2 - 1) =
      2 ^ (N - 3) + 2 ^ ((N - 1) / 2 - 1)

end Audit.A3489s22
