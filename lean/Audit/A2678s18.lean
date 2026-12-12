import Mathlib

set_option autoImplicit false

namespace Audit.A2678s18

noncomputable def mixedDetPoly {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    MvPolynomial (Fin m) (Polynomial ℂ) :=
  Matrix.det fun i j => MvPolynomial.C ((if i = j then Polynomial.X else 0) : Polynomial ℂ) + ∑ k : Fin m, MvPolynomial.X k * MvPolynomial.C (Polynomial.C (A k i j))

noncomputable def mixedCharPoly {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    Polynomial ℂ :=
  MvPolynomial.eval (fun _ => (0 : Polynomial ℂ))
    ((List.finRange m).foldl (fun p i => p - MvPolynomial.pderiv i p) (mixedDetPoly A))

def psdMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ x : Fin d → ℂ,
    0 ≤ (∑ i : Fin d, ∑ j : Fin d, star (x i) * A i j * x j).re ∧
    (∑ i : Fin d, ∑ j : Fin d, star (x i) * A i j * x j).im = 0

def realRootedPoly (p : Polynomial ℂ) : Prop :=
  (∀ n : ℕ, (p.coeff n).im = 0) ∧ ∀ z : ℂ, Polynomial.eval z p = 0 → z.im = 0

def claim_1 : Prop :=
  ∀ (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℂ),
    (∀ i : Fin m, psdMat (A i)) → realRootedPoly (mixedCharPoly A)

end Audit.A2678s18
