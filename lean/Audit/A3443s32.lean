import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s32

structure CodeShape where
  length : Nat
  dimension : Nat
  minimumDistance : Nat
  fieldSize : Nat
  weightEnumerator : Polynomial Nat

def claim_1 : Prop :=
  ∃ (q m N r : Nat),
    q = 9 ∧
    m = 2 ∧
    N = 2 * (q - 1) ∧
    N = 16 ∧
    r = q ^ m ∧
    r % N = 0 ∧
    Nat.gcd ((r - 1) / (q - 1)) N = 2 ∧
    ∃ C : CodeShape,
      C.length = 5 ∧
      C.dimension = 2 ∧
      C.minimumDistance = 4 ∧
      C.fieldSize = 9 ∧
      C.weightEnumerator = 1 + 40 * Polynomial.X ^ 4 + 40 * Polynomial.X ^ 5

end Audit.A3443s32
