import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s18

def claim_1 : Prop :=
  ∀ (n k s : Nat),
    n ≥ 2 ∧ k ≥ 2 ∧ Nat.Coprime k n →
    s = (2 ^ (n - 1) - 1) / ((2 ^ k - 1) * (2 ^ (k - 1) - 1)) →
    s * (2 ^ k - 1) * (2 ^ k - 2) = 2 ^ n - 2

end Audit.A2706s18
