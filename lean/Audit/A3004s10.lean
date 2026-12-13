import Mathlib

set_option autoImplicit false

namespace Audit.A3004s10

noncomputable def vandermondePoly (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
    (MvPolynomial.X p.2 - MvPolynomial.X p.1)
noncomputable def sAntisymmetric (k : ℕ) (f : MvPolynomial (Fin k) ℚ) : Prop :=
  ∀ π : Equiv.Perm (Fin k),
    MvPolynomial.rename π f =
      MvPolynomial.C (((Equiv.Perm.sign π : ℤ) : ℚ)) * f
noncomputable def claim_1 : Prop :=
  ∀ (k : ℕ) (f : MvPolynomial (Fin k) ℚ),
    sAntisymmetric k f →
    ∃ q : MvPolynomial (Fin k) ℚ, f = vandermondePoly k * q

end Audit.A3004s10
