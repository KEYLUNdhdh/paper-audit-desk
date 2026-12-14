import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s11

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

def Setup (p m f q β : Nat) : Prop :=
  p.Prime ∧ VPalindrome p ∧ m ≥ 4 ∧ L p = m + 1 ∧
  10 ^ m + 3 ≤ p ∧ p ≤ 10 ^ (m + 1) - 3 ∧
  ¬ (r p).Prime ∧ 1 ≤ f ∧ q.Prime ∧ 1 ≤ β ∧
  r p = f * q ^ β ∧ q ^ β ∣ r p ∧ ¬ (q ^ (β + 1) ∣ r p) ∧
  ∀ s : Nat, s.Prime → s ∣ r p → s ≤ q

def claim_1 : Prop :=
  ∀ p m f q β : Nat, Setup p m f q β →
    v f = p - v (q ^ β) ∧
    v f = p - q - iota β ∧
    L (v f) = L (p - q - iota β) ∧
    L (v f) ≥ L (p - q - β)

end Audit.A3538s11
