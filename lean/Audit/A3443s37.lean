import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s37

structure CodeShape where
  length : Nat
  dimension : Nat
  minimumDistance : Nat
  fieldSize : Nat
  weightEnumerator : Polynomial Nat

def claim_1 : Prop :=
  ∃ (q m N r : Nat),
    q = 4 ∧
    m = 3 ∧
    N = q - 1 ∧
    N = 3 ∧
    r = q ^ m ∧
    r % N = 0 ∧
    ∃ C : CodeShape,
      C.length = 21 ∧
      C.dimension = 3 ∧
      C.minimumDistance = 12 ∧
      C.fieldSize = 4 ∧
      C.weightEnumerator = 1 + 21 * Polynomial.X ^ 12 + 42 * Polynomial.X ^ 18

end Audit.A3443s37
