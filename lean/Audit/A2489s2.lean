import Mathlib

set_option autoImplicit false

namespace Audit.A2489s2

def permutationPolynomial (m : ℕ) (p : Polynomial (ZMod (2 ^ m))) : Prop :=
  Function.Injective (fun x : ZMod (2 ^ m) => p.eval x)

def claim_1 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m →
    permutationPolynomial m
      (Polynomial.X ^ (2 ^ ((m - 1) / 2) - 1) +
        Polynomial.X ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 2) +
        Polynomial.X ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 1))

end Audit.A2489s2
