import Mathlib

set_option autoImplicit false

namespace Audit.A2706s18

def claim_1 : Prop :=
  ∀ (n k s : ℕ),
    s * (2 ^ k - 1) * (2 ^ k - 2) = 2 ^ n - 2 ∧
    s = (2 ^ (n - 1) - 1) / ((2 ^ k - 1) * (2 ^ (k - 1) - 1))

end Audit.A2706s18
