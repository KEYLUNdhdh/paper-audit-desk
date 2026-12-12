import Mathlib

set_option autoImplicit false

namespace Audit.A2568s1

def PaperRealStable {m : ℕ} (p : MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ x : Fin m → ℝ, (MvPolynomial.eval (fun i => (x i : ℂ)) p).im = 0) ∧
  (∀ z : Fin m → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval z p ≠ 0)
def PaperPSD {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Matrix.IsHermitian A ∧
  ∀ v : Fin d → ℂ,
    0 ≤ (∑ p, ∑ q, starRingEnd ℂ (v p) * A p q * v q).re ∧
    (∑ p, ∑ q, starRingEnd ℂ (v p) * A p q * v q).im = 0
noncomputable def PaperDetPoly {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) : MvPolynomial (Fin m) ℂ :=
  Matrix.det (fun p q => ∑ i, MvPolynomial.X i * MvPolynomial.C (A i p q))
def claim_1 : Prop :=
  ∀ (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℂ),
    (∀ i, PaperPSD (A i)) →
    PaperRealStable (PaperDetPoly A)

end Audit.A2568s1
