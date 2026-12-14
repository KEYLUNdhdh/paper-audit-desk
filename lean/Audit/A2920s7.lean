import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2920s7

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def F (n : Nat) : Nat := fib n

def gP3 (p a₁ a₂ a₃ : Nat) : Nat := 0

def gP2 (p a₁ a₂ : Nat) : Nat := 0

def allowedPairs : List (Nat × Nat) :=
  [(3, 4), (4, 4), (5, 5), (6, 5), (7, 5), (8, 5),
   (9, 6), (10, 6), (11, 6), (12, 6), (13, 6), (14, 6),
   (15, 7), (16, 7), (17, 7), (18, 7), (19, 7), (20, 7),
   (21, 7), (22, 7), (23, 7), (24, 8)]

def claim_1 : Prop :=
  ∀ p h : Nat, (p, h) ∈ allowedPairs →
    ∀ i k : Nat, i ≥ 3 → k ≥ 3 → k ≥ i + h →
      gP3 p (F i) (F (i + 2)) (F (i + k)) =
        gP2 p (F i) (F (i + 2))

end Audit.A2920s7
