import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s7

def delta2 (q m : Nat) : Nat :=
  (q - 1) * q ^ (m - 1) - 1 - q ^ ((m - 1) / 2)

def bchLength (q m : Nat) : Nat :=
  q ^ m - 1

def isOdd (m : Nat) : Prop :=
  m % 2 = 1

structure bchCodeParameters where
  designDistance : Nat
  length : Nat
  dimension : Nat
  minimumDistance : Nat
  dualMinimumDistance : Nat
  weightDistribution : Nat → Nat
  rootOneIncluded : Bool

def claim_1 : Prop :=
  ∀ m : Nat,
    1 < m →
    ∃ c : bchCodeParameters,
      c.designDistance = delta2 2 m ∧
      c.length = bchLength 2 m ∧
      c.rootOneIncluded = true ∧
      ((5 ≤ m ∧ isOdd m) → c.dualMinimumDistance = 5) ∧
      ((4 ≤ m ∧ ¬ isOdd m) → c.dualMinimumDistance = 3)

end Audit.A3424s7
