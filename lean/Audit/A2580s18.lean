import Mathlib

set_option autoImplicit false

namespace Audit.A2580s18

def isRealRootedPoly (p : Polynomial ℂ) : Prop :=
  p ≠ 0 ∧ (∀ n : ℕ, (p.coeff n).im = 0) ∧ ∀ z : ℂ, p.IsRoot z → z.im = 0

def isPosSemidefHermitian {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ x : Fin d → ℂ, 0 ≤ (Finset.univ.sum (fun i : Fin d => star (x i) * Matrix.mulVec A x i)).re

noncomputable def mixedDetPoly {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    MvPolynomial (Option (Fin m)) ℂ :=
  Matrix.det (fun i j => (if i = j then MvPolynomial.X none else 0) +
    Finset.univ.sum (fun k : Fin m => MvPolynomial.X (some k) * MvPolynomial.C (A k i j)))

noncomputable def mixedCharPoly {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    Polynomial ℂ :=
  let P := (List.finRange m).foldl
    (fun f i => f - MvPolynomial.pderiv (some i) f) (mixedDetPoly A)
  MvPolynomial.aeval
    (fun v : Option (Fin m) => match v with
      | none => Polynomial.X
      | some _ => 0) P

def claim_1 : Prop :=
  ∀ (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℂ),
    (∀ i : Fin m, isPosSemidefHermitian (A i)) →
      isRealRootedPoly (mixedCharPoly A)

end Audit.A2580s18
