import Mathlib

set_option autoImplicit false

namespace Audit.A3306s20

def claim_1 : Prop :=
  ∀ (W : ℕ → ℤ) (n : ℕ), 2 ≤ n →
    W (9 * n + 3) =
      -∑ k ∈ Finset.range (3 * n + 2),
        ((Nat.choose (9 * n + 3) (3 * k) : ℤ) * W (3 * k))

end Audit.A3306s20
