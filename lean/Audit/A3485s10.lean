import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s10

def divisors (n : Nat) : Finset Nat :=
  (Finset.Icc 1 n).filter (fun d => d ∣ n)

def claim_1 : Prop :=
  ∀ n : Nat,
    1 ≤ n →
    (Finset.sum (Finset.Icc 1 n) (fun a =>
      if Nat.gcd (a - 1) n = 1 then Nat.gcd (a - 1) n else 0))
      =
      Nat.totient n * (Finset.sum (divisors n) (fun _ => 1))

end Audit.A3485s10
