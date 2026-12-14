import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s15

structure CodeData where
  length : Nat
  dimension : Nat
  nonzeroWeights : List Nat
  minimumDistance : Real
  distribution : List (Real × Nat)

def claim_1 : Prop :=
  ∀ p s m q r N N₁ : Nat,
    p.Prime →
    0 < s →
    0 < m →
    q = p ^ s →
    r = q ^ m →
    1 < N →
    N ∣ r - 1 →
    N₁ = Nat.gcd ((r - 1) / (q - 1)) N →
    ∀ C : CodeData,
      C.length = (r - 1) / N →
      C.dimension = m →
      ∀ w ∈ C.nonzeroWeights,
        ((q - 1) / Nat.gcd (q - 1) (N / N₁)) ∣ w

end Audit.A3443s15
