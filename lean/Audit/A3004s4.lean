import Mathlib

set_option autoImplicit false

namespace Audit.A3004s4

def bar (t : ℂ) : ℂ := 1 - t

def degreeAtMost (A : ℕ) (p : Polynomial ℂ) : Prop :=
  ∀ n : ℕ, p.coeff n ≠ 0 → n ≤ 2 * A

def constantTermPolynomial (A : ℕ) (p : Polynomial ℂ) : ℂ :=
  ∑ n ∈ Finset.range (2 * A + 1),
    p.coeff n * (Nat.choose (2 * A - n) A : ℂ)

def claim_1 : Prop :=
  ∀ (A : ℕ) (p : Polynomial ℂ),
    degreeAtMost A p →
    p.comp (Polynomial.X - 1) = -p →
    constantTermPolynomial A p = 0

end Audit.A3004s4
