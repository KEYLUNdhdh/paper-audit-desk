import Mathlib

set_option autoImplicit false

namespace Audit.A3348s6

def FallingInt (x k : ℕ) : ℤ :=
  ∏ i ∈ Finset.range k, ((x : ℤ) - (i : ℤ))
def claim_1 : Prop :=
  ∀ (q k : ℕ) (M : ℕ → ℤ → ℤ),
    0 < k →
    FallingInt (q - 1) k = ((q : ℤ) - 1) * M k 1 + M k 0 →
    (q : ℤ) * M k 0 =
      FallingInt (q - 1) k -
        ((q : ℤ) - 1) * (M k 1 - M k 0)

end Audit.A3348s6
