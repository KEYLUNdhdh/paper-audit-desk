import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s7

def PrimePower (q : Nat) : Prop :=
  ∃ p r : Nat, Nat.Prime p ∧ q = p ^ r

structure BCHCode (q m : Nat) where
  dimension : Nat
  minimumDistance : Nat
  dualMinimumDistance : Nat

def delta2 (q m : Nat) : Nat :=
  (q - 1) * q ^ (m - 1) - 1 - q ^ ((m - 1) / 2)

def claim_1 : Prop :=
  ∀ m : Nat, 1 < m →
    ∀ c : BCHCode 2 m,
      (5 ≤ m ∧ Odd m → c.dualMinimumDistance = 5) ∧
      (4 ≤ m ∧ ¬ Odd m → c.dualMinimumDistance = 3)

end Audit.A3424s7
