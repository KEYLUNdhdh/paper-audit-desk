import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s3

def digitLengthAux : Nat → Nat
  | 0 => 0
  | n + 1 => digitLengthAux ((n + 1) / 10) + 1
termination_by n => n
decreasing_by omega

def L (n : Nat) : Nat := digitLengthAux n

def claim_1 : Prop :=
  ∀ n ℓ : Nat, 1 ≤ n ∧ 1 ≤ ℓ →
    (L n = ℓ ↔ 10 ^ (ℓ - 1) ≤ n ∧ n < 10 ^ ℓ)

end Audit.A3538s3
