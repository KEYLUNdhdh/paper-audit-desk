import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s6

def signPi (m a : Nat) : Int :=
  if m % 2 = 1 then
    (if m % 2 = 1 then 1 else -1 : Int)
  else if m % 4 = 2 then
    1
  else
    (-1 : Int) ^ ((a - 1) / 2)

def signInverse (q : Nat) : Int :=
  signPi (q - 1) ((q - 2) % (q - 1))

def claim_1 : Prop :=
  ∀ q : Nat,
    q ≥ 5 →
    q % 2 = 1 →
    q % 3 = 2 →
    signInverse q =
      signPi (q - 1) ((q - 2) % (q - 1)) ∧
      signInverse q = (-1 : Int) ^ ((q + 1) / 2)

end Audit.A3912s6
