import Mathlib

set_option autoImplicit false

namespace Audit.A3004s11

noncomputable def deltaPoly (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  (∏ i : Fin k, (1 - 2 * MvPolynomial.X i)) *
    ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
      ((MvPolynomial.X p.2 - MvPolynomial.X p.1) *
        (MvPolynomial.X p.2 + MvPolynomial.X p.1 - 1))
noncomputable def signedSubst (k : ℕ) (π : Equiv.Perm (Fin k))
    (ε : Fin k → Bool) : Fin k → MvPolynomial (Fin k) ℚ :=
  fun i => if ε (π i) then 1 - MvPolynomial.X (π i) else MvPolynomial.X (π i)
noncomputable def wAntisymmetric (k : ℕ) (f : MvPolynomial (Fin k) ℚ) : Prop :=
  ∀ (π : Equiv.Perm (Fin k)) (ε : Fin k → Bool),
    MvPolynomial.aeval (signedSubst k π ε) f =
      MvPolynomial.C
        (((Equiv.Perm.sign π : ℤ) : ℚ) *
          (-1) ^ (Finset.univ.filter (fun i => ε i)).card) * f
noncomputable def claim_1 : Prop :=
  ∀ (k : ℕ) (f : MvPolynomial (Fin k) ℚ),
    wAntisymmetric k f →
    ∃ q : MvPolynomial (Fin k) ℚ, f = deltaPoly k * q

end Audit.A3004s11
