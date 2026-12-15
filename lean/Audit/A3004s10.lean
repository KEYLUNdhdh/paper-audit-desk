import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s10

noncomputable def vandermondeProd (k : ℕ) : MvPolynomial (Fin k) ℚ :=
  ∏ p ∈ Finset.filter (fun p : Fin k × Fin k => p.1 < p.2) Finset.univ, (MvPolynomial.X p.2 - MvPolynomial.X p.1)
def antisymmetricPoly (k : ℕ) (f : MvPolynomial (Fin k) ℚ) : Prop :=
  ∀ π : Equiv.Perm (Fin k), MvPolynomial.aeval (fun i => MvPolynomial.X (π i)) f = ((Equiv.Perm.sign π : ℤ) : ℚ) • f
def claim_1 : Prop :=
  ∀ (k : ℕ) (f : MvPolynomial (Fin k) ℚ), antisymmetricPoly k f → ∃ q : MvPolynomial (Fin k) ℚ, f = vandermondeProd k * q

end Audit.A3004s10
