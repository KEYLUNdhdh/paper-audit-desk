import Mathlib

set_option autoImplicit false

namespace Audit.A3004s7

structure LaurentPoly where
  coeff : ℤ → ℝ
  finiteSupport : ∃ L U : ℤ, ∀ b : ℤ, coeff b ≠ 0 → L ≤ b ∧ b ≤ U
  degree : ℕ
  degree_spec : ∀ b : ℤ, coeff b ≠ 0 → b ≤ (degree : ℤ)

def residue (A : ℕ) (P : LaurentPoly) (useBar : Bool) : ℝ :=
  P.coeff (-1)

def claim_1 : Prop :=
  ∀ A : ℕ, ∀ P : LaurentPoly,
    P.degree ≤ 2 * A →
      residue A P false = residue A P true

end Audit.A3004s7
