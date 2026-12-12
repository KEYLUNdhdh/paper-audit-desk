import Mathlib

set_option autoImplicit false

namespace Audit.A2580s14

noncomputable def toComplexMv {m : ℕ} (p : MvPolynomial (Fin m) ℝ) : MvPolynomial (Fin m) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ) p

noncomputable def IsRealStable {m : ℕ} (p : MvPolynomial (Fin m) ℝ) : Prop :=
  ∀ z : Fin m → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval z (toComplexMv p) ≠ 0

noncomputable def claim_1 : Prop :=
  ∀ (m : ℕ) (hm : 0 < m) (p : MvPolynomial (Fin m) ℝ),
    IsRealStable p →
    IsRealStable (p - MvPolynomial.pderiv (⟨0, hm⟩ : Fin m) p)

end Audit.A2580s14
