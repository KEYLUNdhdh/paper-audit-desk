import Mathlib

set_option autoImplicit false

namespace Audit.A3348s36

def claim_1 : Prop :=
  ∀ n k : ℕ,
    ∑ j ∈ Finset.range (k + 1), (j + n).choose n =
      (k + n + 1).choose (n + 1)

end Audit.A3348s36
