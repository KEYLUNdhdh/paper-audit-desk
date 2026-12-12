import Mathlib

set_option autoImplicit false

namespace Audit.A2568s29

noncomputable def auxProdDeriv {R : Type*} [CommRing R] {d : ℕ} (P : MvPolynomial (Fin d) R) :
    MvPolynomial (Fin d) R :=
  let fs : List (MvPolynomial (Fin d) R → MvPolynomial (Fin d) R) :=
    Finset.univ.toList.map (fun i => fun Q => MvPolynomial.pderiv i Q)
  (fs.foldr Function.comp id) P

noncomputable def auxProdOneSubDeriv {R : Type*} [CommRing R] {d : ℕ} (P : MvPolynomial (Fin d) R) :
    MvPolynomial (Fin d) R :=
  let fs : List (MvPolynomial (Fin d) R → MvPolynomial (Fin d) R) :=
    Finset.univ.toList.map (fun i => fun Q => Q - MvPolynomial.pderiv i Q)
  (fs.foldr Function.comp id) P

noncomputable def auxDetZ {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    MvPolynomial (Fin d) ℂ :=
  Matrix.det (fun a b => ∑ i, MvPolynomial.X i * MvPolynomial.C (A i a b))

noncomputable def auxMixedDiscriminant {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  MvPolynomial.eval (0 : Fin d → ℂ) (auxProdDeriv (auxDetZ A))

noncomputable def auxDetXZ {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    MvPolynomial (Fin d) (Polynomial ℂ) :=
  Matrix.det (fun a b =>
    (if a = b then MvPolynomial.C Polynomial.X else 0) +
      ∑ i, MvPolynomial.X i * MvPolynomial.C (Polynomial.C (A i a b)))

noncomputable def auxMixedCharPoly {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    Polynomial ℂ :=
  MvPolynomial.eval (0 : Fin d → Polynomial ℂ) (auxProdOneSubDeriv (auxDetXZ A))

def claim_1 : Prop :=
  ∀ (d : ℕ) (A : Fin d → Matrix (Fin d) (Fin d) ℂ),
    (auxMixedCharPoly A).coeff 0 = auxMixedDiscriminant A

end Audit.A2568s29
