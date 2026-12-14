import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s34

structure Code where
  fieldSize : Nat
  ambientSize : Nat
  length : Nat
  dimension : Nat
  minimumDistance : Nat
  weights : Nat → Nat
  linear : Prop
  cyclic : Prop

def IsIrreducibleCyclicCode (r q N : Nat) (code : Code) : Prop :=
  code.ambientSize = r ∧
  code.fieldSize = q ∧
  code.length = (r - 1) / N ∧
  code.linear ∧
  code.cyclic

def claim_1 : Prop :=
  ∃ p s : ℕ,
    Nat.Prime p ∧
    7 = p ^ s ∧
    1 ≤ s ∧
    (343 : ℕ) = 7 ^ 3 ∧
    6 < 343 ∧
    (6 : ℕ) ∣ 343 - 1 ∧
    ∃ code : Code,
      IsIrreducibleCyclicCode 343 7 6 code ∧
      code.length = 57 ∧
      code.dimension = 3 ∧
      code.minimumDistance = 45 ∧
      code.weights 0 = 1 ∧
      code.weights 45 = 114 ∧
      code.weights 48 = 114 ∧
      code.weights 54 = 114 ∧
      ∀ w : ℕ, (w = 0 ∨ w = 45 ∨ w = 48 ∨ w = 54) → code.weights w = 0

end Audit.A3443s34
