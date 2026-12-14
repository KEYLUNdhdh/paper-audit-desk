import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s4

def delta2 (q m : Nat) : Nat :=
  (q - 1) * q ^ (m - 1) - 1 - q ^ ((m - 1) / 2)

def cyclotomicCoset (q n i : Nat) : Set Nat :=
  {x | ∃ j : Nat, x = (i * q ^ j) % n}

def isCosetLeader (q n i : Nat) : Prop :=
  i ∈ cyclotomicCoset q n i ∧ ∀ x ∈ cyclotomicCoset q n i, i <= x

def isSecondLargestLeader (q n i : Nat) : Prop :=
  isCosetLeader q n i ∧ ∃ t : Nat, isCosetLeader q n t ∧ i < t ∧
    (∀ y : Nat, isCosetLeader q n y -> y <= t) ∧
    ∀ y : Nat, isCosetLeader q n y -> y <= i ∨ y = t

def claim_1 : Prop :=
  ∀ (q m : Nat), (∃ p e : Nat, p.Prime ∧ 0 < e ∧ q = p ^ e) -> 1 < m ->
    isSecondLargestLeader q (q ^ m - 1) (delta2 q m) ∧
    (cyclotomicCoset q (q ^ m - 1) (delta2 q m)).ncard =
      (if m % 2 = 1 then m else m / 2)

end Audit.A3424s4
