import Mathlib

set_option autoImplicit false

namespace Audit.A2568s21

noncomputable def matPoly {m d : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (s : ℂ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin m) ℂ) :=
  fun a b => MvPolynomial.C (s * if a = b then 1 else 0) +
    ∑ i, MvPolynomial.X i * MvPolynomial.C (A i a b)

noncomputable def detPoly {m d : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (s : ℂ) :
    MvPolynomial (Fin m) ℂ :=
  Matrix.det (matPoly A s)

noncomputable def applyDiffOps {m : ℕ} (p : MvPolynomial (Fin m) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  Finset.univ.toList.foldl (fun q i => q - MvPolynomial.pderiv i q) p

noncomputable def mixedValue {m d : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (x : ℂ) : ℂ :=
  MvPolynomial.eval (fun _ => 0) (applyDiffOps (detPoly A x))

noncomputable def altMixedValue {m d : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (x : ℂ) : ℂ :=
  MvPolynomial.eval (fun _ => x) (applyDiffOps (detPoly A 0))

def isHermitianPosSemidef {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ v : Fin d → ℂ, 0 ≤ (∑ i, ∑ j, star (v i) * A i j * v j).re

def claim_1 : Prop :=
  ∀ (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (x : ℂ),
    (∀ i, isHermitianPosSemidef (A i)) →
    (∑ i, A i) = 1 →
    mixedValue A x = altMixedValue A x

end Audit.A2568s21
