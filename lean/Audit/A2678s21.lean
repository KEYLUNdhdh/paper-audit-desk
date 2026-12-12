import Mathlib

set_option autoImplicit false

namespace Audit.A2678s21

open scoped ComplexOrder

noncomputable def applyList {ι : Type} [DecidableEq ι] : List ι → MvPolynomial ι ℂ → MvPolynomial ι ℂ
  | [], p => p
  | i :: rest, p => applyList rest (p - MvPolynomial.pderiv i p)

noncomputable def detYPoly {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  Matrix.det fun i j => ∑ k : Fin m, MvPolynomial.X k * MvPolynomial.C (A k i j)

noncomputable def detXZPoly {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial (Option (Fin m)) ℂ :=
  Matrix.det fun i j =>
    (if i = j then MvPolynomial.X Option.none else 0) +
      ∑ k : Fin m, MvPolynomial.X (Option.some k) * MvPolynomial.C (A k i j)

noncomputable def mixedEval {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (x : ℂ) : ℂ :=
  MvPolynomial.eval
    (fun v => match v with
      | Option.none => x
      | Option.some _ => 0)
    (applyList ((Finset.univ : Finset (Fin m)).toList.map Option.some) (detXZPoly A))

noncomputable def rhsEval {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (x : ℂ) : ℂ :=
  MvPolynomial.eval (fun _ => x)
    (applyList (Finset.univ : Finset (Fin m)).toList (detYPoly A))

noncomputable def claim_1 : Prop :=
  ∀ (m n : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ),
    (∀ i, Matrix.IsHermitian (A i)) →
    (∀ i, Matrix.PosSemidef (A i)) →
    (∑ i, A i = 1) →
    ∀ x : ℂ, mixedEval A x = rhsEval A x

end Audit.A2678s21
