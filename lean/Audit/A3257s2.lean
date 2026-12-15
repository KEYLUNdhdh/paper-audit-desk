import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s2

/-- Corollary 3.4: The B-operator commutation relation. -/
def claim_1 : Prop :=
  ∀ (Op : Type*) [Ring Op] (q : Op) (B : ℤ → Op),
    (∀ m n : ℤ, q * B m * B n - B (m + 1) * B (n - 1) = q * B n * B m - B (n - 1) * B (m + 1)) ∧
    (∀ m : ℤ, B m * B (m + 1) = q * B (m + 1) * B m)

end Audit.A3257s2
