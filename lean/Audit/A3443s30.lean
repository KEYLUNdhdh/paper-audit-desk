import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s30

def WeightDistribution := Nat → Nat

structure IrreducibleCyclicCode where
  p : Nat
  q : Nat
  s : Nat
  r : Nat
  m : Nat
  N : Nat
  length : Nat
  dimension : Nat
  minimumDistance : Nat
  fieldSize : Nat
  distribution : WeightDistribution
  isCyclic : Prop
  isIrreducible : Prop

def claim_1 : Prop :=
  ∃ C : IrreducibleCyclicCode,
    C.p = 3 ∧
    C.q = 3 ∧
    C.s = 1 ∧
    C.r = 3 ^ 55 ∧
    C.m = 55 ∧
    C.N = 11 ^ 2 ∧
    C.length = 1441729016604299000588186 ∧
    C.dimension = 55 ∧
    C.minimumDistance = 961152677733830625644778 ∧
    C.fieldSize = 3 ∧
    C.isCyclic ∧
    C.isIrreducible ∧
    (∀ w : Nat,
      C.distribution w =
        if w = 961152677733830625644778 then 6
        else if w = 961152677735964537698190 then 55
        else if w = 961152677736445713945528 then 55
        else if w = 961152677738914357301436 then 5
        else 0)

end Audit.A3443s30
