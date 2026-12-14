import Mathlib

set_option autoImplicit false

namespace Audit.A3306s84

noncomputable def omega : ℂ :=
  ((-1 : ℂ) + Complex.sqrt (-3 : ℂ)) / 2

def claim_1 : Prop :=
  ∀ n : Nat,
    (∑ k ∈ Finset.range n,
      (Nat.choose (3 * n) (3 * k + 2) : ℂ) *
        ((-1 : ℂ) ^ ((k : ℤ) - 1)) * 8) =
      (-8 / 3 : ℂ) *
        ∑ j ∈ Finset.range 3,
          omega ^ j * (1 + omega ^ j) ^ (3 * n)

end Audit.A3306s84
