import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s5

def jacobi (a : Int) (m : Nat) : Int :=
  if m % 2 = 1 then
    (∏ p ∈ Finset.filter (fun p : Nat => Nat.Prime p ∧ m % p = 0)
      (Finset.range (m + 1)),
      if p = 2 then 1 else
        let r := a % (p : Int)
        if r = 0 then 0 else if r % p = 1 then 1 else -1 : Int)
  else 0

def signPi (m a : Nat) : Int :=
  if m % 2 = 1 then
    jacobi (a : Int) m
  else if m % 4 = 2 then
    1
  else
    (-1 : Int) ^ ((a - 1) / 2)

def claim_1 : Prop :=
  ∀ m a : Nat,
    m ≥ 1 →
    Nat.gcd a m = 1 →
    signPi m a =
      if m % 2 = 1 then
        jacobi (a : Int) m
      else if m % 4 = 2 then
        1
      else
        (-1 : Int) ^ ((a - 1) / 2)

end Audit.A3912s5
