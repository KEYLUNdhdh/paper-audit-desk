import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s35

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
  let p : Nat := 2
  let s : Nat := 2
  let q : Nat := 4
  let m : Nat := 6
  let r : Nat := 4096
  let N : Nat := 3
  let n : Nat := 1365
  p.Prime ∧
  s > 0 ∧
  q = p ^ s ∧
  m > 0 ∧
  r = q ^ m ∧
  N > 1 ∧
  N ∣ r - 1 ∧
  n = (r - 1) / N ∧
  ∃ C : CodeDescription,
    C.label = CodeLabel.irreducibleCyclic r N ∧
    C.fieldSize = q ∧
    C.r = r ∧
    C.N = N ∧
    C.length = 1365 ∧
    C.dimension = 6 ∧
    C.minDistance = 1008 ∧
    C.weightDistribution 0 = 1 ∧
    C.weightDistribution 1008 = 2730 ∧
    C.weightDistribution 1056 = 1365 ∧
    ∀ i : Nat, i ≠ 0 ∧ i ≠ 1008 ∧ i ≠ 1056 →
      C.weightDistribution i = 0

end Audit.A3443s35
