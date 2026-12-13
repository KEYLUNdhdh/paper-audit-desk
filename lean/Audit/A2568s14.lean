import Mathlib

set_option autoImplicit false

namespace Audit.A2568s14

def IsRealStable {m : ℕ} (p : MvPolynomial (Fin m) ℝ) : Prop :=
  ∀ z : Fin m → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) p) ≠ 0

noncomputable def firstDeriv {m : ℕ} (i : Fin m) (p : MvPolynomial (Fin m) ℝ) : MvPolynomial (Fin m) ℝ :=
  MvPolynomial.pderiv i p

def claim_1 : Prop :=
  ∀ (m : ℕ) (hm : 0 < m) (p : MvPolynomial (Fin m) ℝ), IsRealStable p → IsRealStable (p - firstDeriv ⟨0, hm⟩ p)

end Audit.A2568s14
