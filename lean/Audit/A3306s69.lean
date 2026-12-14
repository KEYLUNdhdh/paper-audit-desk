import Mathlib

set_option autoImplicit false

namespace Audit.A3306s69

def claim_1 : Prop :=
  ∀ (n α : ℕ) (E : ℕ → ℕ → ℂ),
    0 < α →
    E n α =
      ∑ k ∈ Finset.range (n + 1),
        (-(1 : ℂ) / 2) ^ k *
          ((α + n).choose (n - k) : ℂ) *
          ((α + k - 1).choose k : ℂ) *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℂ) * ((k : ℂ) - 2 * j) ^ n

end Audit.A3306s69
