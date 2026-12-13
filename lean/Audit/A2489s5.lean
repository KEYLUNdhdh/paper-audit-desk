import Mathlib

set_option autoImplicit false

namespace Audit.A2489s5

def permutationPolynomial (m : ℕ) (p : Polynomial (ZMod (2 ^ m))) : Prop :=
  Function.Injective (fun x : ZMod (2 ^ m) => p.eval x)

def claim_1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → Even m →
    permutationPolynomial m
      (Polynomial.X ^ 1 +
        Polynomial.X ^ (2 ^ ((m + 2) / 2) - 1) +
        Polynomial.X ^ (2 ^ m - 2 ^ (m / 2) + 1))

end Audit.A2489s5
