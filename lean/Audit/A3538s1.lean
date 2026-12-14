import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s1

def digitLengthAux : Nat → Nat
  | 0 => 0
  | n + 1 => digitLengthAux ((n + 1) / 10) + 1
termination_by n => n
decreasing_by omega

def L (n : Nat) : Nat := digitLengthAux n

def reverseAux : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => reverseAux ((n + 1) / 10) (10 * acc + (n + 1) % 10)
termination_by n acc => n
decreasing_by omega

def r (n : Nat) : Nat := reverseAux n 0

def iota (α : Nat) : Nat := if α > 1 then α else 0

def v (n : Nat) : Nat :=
  (Finset.range (n + 1)).sum fun p =>
    if p.Prime then p + iota (n.factorization p) else 0

def VPalindrome (n : Nat) : Prop :=
  n ≥ 1 ∧ ¬ (10 ∣ n) ∧ n ≠ r n ∧ v n = v (r n)

def claim_1 : Prop :=
  ∀ p : Nat, VPalindrome p ∧ p.Prime ↔
    ∃ m : Nat, m ≥ 4 ∧ p = 5 * 10 ^ m - 1 ∧
      (5 * 10 ^ m - 3).Prime ∧ p.Prime

end Audit.A3538s1
