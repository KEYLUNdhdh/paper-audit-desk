import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3922s29

def myChoose : Int → Nat → Int
  | x, k => (Finset.range k).prod (fun i => x - (i : Int)) / (Nat.factorial k : Int)

def R1 (p q i : Nat) : Int :=
  -((-1 : Int) ^ (i / p)) * myChoose ((q / p : Int) - 1) (i / p)

def S (p q k b : Nat) : Int :=
  if b < p
  then (Finset.range (k + 1)).sum (fun i =>
    if i % p = b then R1 p q i else 0)
  else 0

def claim_1 : Prop :=
  ∀ (p q k b : Nat),
    Nat.Prime p →
    q > 0 →
    p ∣ q →
    S p q k b ≤ myChoose ((q / p : Int) - 2) (k / p)

end Audit.A3922s29
