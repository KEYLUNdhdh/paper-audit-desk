import Mathlib

set_option autoImplicit false

namespace Audit.A2920s1

def gcdList : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.gcd x (gcdList xs)

def maxSeq (m : Nat → Nat) : Nat → Nat
  | 0 => m 0
  | n + 1 => max (m (n + 1)) (maxSeq m n)

def gP (p : Nat) (a : List Nat) : Nat := 0

def nP (p : Nat) (a : List Nat) : Nat := 0

def claim_1 : Prop :=
  ∀ (k p μ : Nat) (a : List Nat) (a1 : Nat) (rest : List Nat) (m : Nat → Nat),
    k ≥ 2 ∧ p ≥ 0 ∧ μ ≥ 1 ∧ a = a1 :: rest ∧ a1 > 0 ∧
    (∀ x ∈ rest, x > 0) ∧ gcdList a = 1 →
      gP p a = maxSeq m a1 - a1 ∧
      nP p a = (∑ j ∈ Finset.range a1, m j) / a1 - (a1 - 1) / 2

end Audit.A2920s1
