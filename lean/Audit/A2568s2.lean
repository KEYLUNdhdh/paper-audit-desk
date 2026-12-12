import Mathlib

set_option autoImplicit false

namespace Audit.A2568s2

def IsRealStable {ι : Type} [DecidableEq ι] (p : MvPolynomial ι ℝ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) p) ≠ 0

noncomputable def restrictedPoly {n : ℕ} (a : ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (Fin.cons (MvPolynomial.C a) (fun i => MvPolynomial.X i) : Fin (n + 1) → MvPolynomial (Fin n) ℝ) p

def claim_1 : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℝ) (a : ℝ), IsRealStable p → IsRealStable (restrictedPoly a p)

end Audit.A2568s2
