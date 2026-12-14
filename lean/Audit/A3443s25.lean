import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s25

structure IrreducibleCyclicCode where
  p : Nat
  s : Nat
  m : Nat
  q : Nat
  r : Nat
  N : Nat
  n : Nat
  m0 : Nat
  length : Nat
  dimension : Nat
  weightEnumerator : Polynomial Nat
  nonzeroWeights : List Nat
  pPrime : Nat.Prime p
  sPositive : 0 < s
  mPositive : 0 < m
  qDefinition : q = p ^ s
  rDefinition : r = q ^ m
  nPositive : 1 < N
  nDivides : (r - 1) % N = 0
  nDefinition : n = (r - 1) / N
  lengthDefinition : length = n
  m0DividesM : m0 ∣ m
  dimensionDefinition : dimension = m0

def claim_1 : Prop :=
  ∃ C : IrreducibleCyclicCode,
    C.p = 3 ∧
    C.s = 1 ∧
    C.m = 4 ∧
    C.q = 3 ∧
    C.r = 81 ∧
    C.N = 2 ∧
    C.n = 40 ∧
    C.m0 = 4 ∧
    C.length = 40 ∧
    C.dimension = 4 ∧
    C.weightEnumerator = 1 + 40 * Polynomial.X ^ 24 + 40 * Polynomial.X ^ 30 ∧
    C.nonzeroWeights = [24, 30] ∧
    (∀ w ∈ C.nonzeroWeights, 2 ∣ w) ∧
    Nat.gcd 24 30 = 6

end Audit.A3443s25
