import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s5

def ctA (A : Nat) (P : Polynomial ℚ) : ℚ :=
  ∑ i ∈ Finset.range (A + 1), (Nat.choose (A + (A - i)) A : ℚ) * P.coeff i
def claim_1 : Prop :=
  ∀ (A : Nat) (P : Polynomial ℚ), P.natDegree ≤ 2 * A →
    ctA A P = ctA A (P.comp (1 - Polynomial.X))

end Audit.A3004s5
