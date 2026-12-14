import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s25

structure CodeData where
  length : Nat
  dimension : Nat
  nonzeroWeights : List Nat
  minimumDistance : Real
  distribution : List (Real × Nat)

def WeightEnumerator (C : CodeData) : List (Real × Nat) :=
  C.distribution

def claim_1 : Prop :=
  ∀ p s m q r N : Nat,
    p.Prime →
    0 < s →
    0 < m →
    q = p ^ s →
    r = q ^ m →
    1 < N →
    N ∣ r - 1 →
    q = 3 →
    m = 4 →
    N = 2 →
    ∃ C : CodeData,
      C.length = 40 ∧
      C.dimension = 4 ∧
      WeightEnumerator C =
        [((1 : Real), 1), ((24 : Real), 40), ((30 : Real), 40)] ∧
      ∀ w ∈ C.nonzeroWeights, 2 ∣ w ∧
      Nat.gcd 24 30 = 6

end Audit.A3443s25
