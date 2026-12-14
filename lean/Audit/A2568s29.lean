import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2568s29

noncomputable def applyOps {d : ℕ} {R : Type*} [CommRing R] (p : MvPolynomial (Fin d) R) : MvPolynomial (Fin d) R :=
  Finset.univ.val.toList.foldl (fun q i => q - MvPolynomial.pderiv i q) p

noncomputable def detZ {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℂ) : MvPolynomial (Fin d) ℂ :=
  Matrix.det fun i j => ∑ k, MvPolynomial.X k * MvPolynomial.C (A k i j)

noncomputable def mixedDisc {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  MvPolynomial.eval 0 (applyOps (detZ A))

noncomputable def mixedCharPoly {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℂ) : Polynomial ℂ :=
  MvPolynomial.eval 0 (applyOps (Matrix.det fun i j =>
    (if i = j then MvPolynomial.C Polynomial.X else 0) +
      ∑ k, MvPolynomial.X k * MvPolynomial.C (Polynomial.C (A k i j))))

def claim_1 : Prop :=
  ∀ (d : ℕ) (A : Fin d → Matrix (Fin d) (Fin d) ℂ),
    (mixedCharPoly A).coeff 0 = mixedDisc A ∧
    mixedDisc A = MvPolynomial.eval (0 : Fin d → ℂ) (applyOps (detZ A))

end Audit.A2568s29
