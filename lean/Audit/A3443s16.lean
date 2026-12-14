import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s16

structure CodeData where
  length : Nat
  dimension : Nat
  nonzeroWeights : List Nat
  minimumDistance : Real
  distribution : List (Real × Nat)

def IsConstantWeight (C : CodeData) : Prop :=
  ∃ w : Nat, 0 < w ∧ ∀ x ∈ C.nonzeroWeights, x = w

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
    Nat.gcd ((r - 1) / (q - 1)) N = 1 →
    ∃ C : CodeData,
      C.length = (q ^ m - 1) / N ∧
      C.dimension = m ∧
      C.minimumDistance = ((q - 1 : Nat) : Real) * (q : Real) ^ (m - 1) / N ∧
      IsConstantWeight C ∧
      WeightEnumerator C =
        [((1 : Real), 1),
         (((q - 1 : Nat) : Real) * (q : Real) ^ (m - 1) / N, r - 1)]

end Audit.A3443s16
