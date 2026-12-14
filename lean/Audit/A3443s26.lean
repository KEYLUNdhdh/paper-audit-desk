import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s26

inductive CodeLabel where
  | irreducibleCyclic (r N : Nat)

structure CodeDescription where
  label : CodeLabel
  fieldSize : Nat
  r : Nat
  N : Nat
  length : Nat
  dimension : Nat
  minDistance : Nat
  weightDistribution : Nat → Nat

def claim_1 : Prop :=
  let p : Nat := 3
  let s : Nat := 1
  let q : Nat := 3
  let m : Nat := 4
  let r : Nat := 81
  let N : Nat := 2
  let n : Nat := 40
  let N₁ : Nat := 2
  p.Prime ∧
  s > 0 ∧
  q = p ^ s ∧
  m > 0 ∧
  r = q ^ m ∧
  N > 1 ∧
  N ∣ r - 1 ∧
  n = (r - 1) / N ∧
  N₁ = Nat.gcd (r - 1) (q - 1) ∧
  N₁ = 2 ∧
  ∃ C : CodeDescription,
    C.label = CodeLabel.irreducibleCyclic r N ∧
    C.fieldSize = q ∧
    C.r = r ∧
    C.N = N ∧
    C.length = 40 ∧
    C.dimension = 4 ∧
    C.minDistance = 24 ∧
    C.weightDistribution 0 = 1 ∧
    C.weightDistribution 24 = 40 ∧
    C.weightDistribution 30 = 40 ∧
    ∀ i : Nat, i ≠ 0 ∧ i ≠ 24 ∧ i ≠ 30 →
      C.weightDistribution i = 0

end Audit.A3443s26
