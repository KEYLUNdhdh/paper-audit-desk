import Mathlib

set_option autoImplicit false

namespace Audit.A2568s22

noncomputable def detLinearPoly {d : ℕ} (A B Cm : Matrix (Fin d) (Fin d) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  Matrix.det (fun i j =>
    MvPolynomial.C (A i j) * MvPolynomial.X 0 +
    MvPolynomial.C (B i j) * MvPolynomial.X 1 +
    MvPolynomial.C (Cm i j))

def IsPosSemidef {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  A.IsHermitian ∧
    ∀ x : Fin d → ℂ, ∃ r : ℝ, 0 ≤ r ∧
      (∑ i : Fin d, star (x i) * (Matrix.mulVec A x) i) = Complex.ofReal r

def IsBivariateRealStable (p : MvPolynomial (Fin 2) ℂ) : Prop :=
  (∃ q : MvPolynomial (Fin 2) ℝ, MvPolynomial.map (algebraMap ℝ ℂ) q = p) ∧
  (∀ z : Fin 2 → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval z p ≠ 0)

def claim_1 : Prop :=
  ∀ (d : ℕ) (p : MvPolynomial (Fin 2) ℂ),
    IsBivariateRealStable p →
    p.totalDegree = d →
    ∃ A B Cm : Matrix (Fin d) (Fin d) ℂ,
      IsPosSemidef A ∧ IsPosSemidef B ∧ Cm.IsHermitian ∧
      (p = detLinearPoly A B Cm ∨ p = -detLinearPoly A B Cm)

end Audit.A2568s22
