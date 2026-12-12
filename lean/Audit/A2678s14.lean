import Mathlib

set_option autoImplicit false

namespace Audit.A2678s14

def IsStable {m : ℕ} (q : MvPolynomial (Fin m) ℂ) : Prop :=
  ∀ z : Fin m → ℂ, (∀ i, 0 < Complex.im (z i)) → MvPolynomial.eval z q ≠ 0

def IsRealStable {m : ℕ} (p : MvPolynomial (Fin m) ℝ) : Prop :=
  IsStable (MvPolynomial.map (algebraMap ℝ ℂ) p)

noncomputable def derivAt {m : ℕ} (i : Fin m) (p : MvPolynomial (Fin m) ℝ) : MvPolynomial (Fin m) ℝ :=
  MvPolynomial.pderiv i p

noncomputable def oneSubDerivAt {m : ℕ} (i : Fin m) (p : MvPolynomial (Fin m) ℝ) : MvPolynomial (Fin m) ℝ :=
  p - derivAt i p

def claim_1 : Prop :=
  ∀ (m : ℕ) (hm : 0 < m) (p : MvPolynomial (Fin m) ℝ),
    IsRealStable p → IsRealStable (oneSubDerivAt ⟨0, hm⟩ p)

end Audit.A2678s14
