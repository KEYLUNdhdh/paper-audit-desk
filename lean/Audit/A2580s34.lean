import Mathlib

set_option autoImplicit false

namespace Audit.A2580s34

noncomputable def assocLaguerre (d m : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose m (d - j) : ℝ) / (Nat.factorial j : ℝ)) * Polynomial.X ^ j

noncomputable def mixedDetPoly (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℝ) (x : ℝ) :
    MvPolynomial (Fin m) ℝ :=
  Matrix.det (fun p q =>
    MvPolynomial.C (if p = q then x else 0) +
      ∑ i, MvPolynomial.C (A i p q) * MvPolynomial.X i)

noncomputable def mixedCharFun (d m : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℝ) (x : ℝ) : ℝ :=
  MvPolynomial.eval (fun _ => (0 : ℝ))
    ((List.finRange m).foldl (fun p i => p - MvPolynomial.pderiv i p) (mixedDetPoly d m A x))

def claim_1 : Prop :=
  ∀ d m : ℕ, 0 < d → d ≤ m →
    ∀ A : Fin m → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, Matrix.IsHermitian (A i)) →
      (∀ i, Matrix.PosSemidef (A i)) →
      (∑ i, A i = 1) →
      (∀ i, Matrix.trace (A i) = (d : ℝ) / (m : ℝ)) →
      (∀ i, A i = (m : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) →
      ∃ c : ℝ, c ≠ 0 ∧ ∀ x : ℝ,
        mixedCharFun d m A x =
          c * Polynomial.eval ((m : ℝ) * x) (assocLaguerre d m)

end Audit.A2580s34
