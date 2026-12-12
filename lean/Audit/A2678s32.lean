import Mathlib

set_option autoImplicit false

namespace Audit.A2678s32

noncomputable def squarefreeCoeffMV (d : ℕ) (S : Finset (Fin d))
    (p : MvPolynomial (Fin d) ℂ) : ℂ :=
  ∑ T ∈ S.powerset, ((-1 : ℂ) ^ (S.card - T.card)) *
    MvPolynomial.eval (fun i => if i ∈ T then (1 : ℂ) else 0) p

noncomputable def mixedDetPoly (d : ℕ) (A : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    Polynomial (MvPolynomial (Fin d) ℂ) :=
  Matrix.det (fun p q =>
    (if p = q then Polynomial.X else 0) +
    ∑ i : Fin d, Polynomial.C (MvPolynomial.X i * MvPolynomial.C (A i p q)))

noncomputable def mvDerivIter (d : ℕ) :
    ℕ → Polynomial (MvPolynomial (Fin d) ℂ) → Polynomial (MvPolynomial (Fin d) ℂ)
  | 0, p => p
  | (n + 1), p => Polynomial.derivative (mvDerivIter d n p)

noncomputable def mvCoeffAt (d k : ℕ)
    (p : Polynomial (MvPolynomial (Fin d) ℂ)) : MvPolynomial (Fin d) ℂ :=
  MvPolynomial.C ((Nat.factorial k : ℂ)⁻¹) *
    Polynomial.eval 0 (mvDerivIter d k p)

noncomputable def mixedCharPolyDef (d : ℕ) (A : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    Polynomial ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))),
    Polynomial.C (((-1 : ℂ) ^ S.card) *
      squarefreeCoeffMV d S (mvCoeffAt d (d - S.card) (mixedDetPoly d A)))

noncomputable def matchingPolyDef (d : ℕ) (w : Fin d → Fin d → ℂ) :
    Polynomial ℂ :=
  ∑ M ∈ (Finset.univ : Finset (Finset (Fin d × Fin d))),
    Polynomial.C (((-1 : ℂ) ^ M.card) * (∏ e ∈ M, w e.1 e.2) *
      (∏ e ∈ M, ∏ f ∈ M,
        if e ≠ f ∧ (e.1 = f.1 ∨ e.2 = f.2) then (0 : ℂ) else 1)) *
      Polynomial.X ^ (d - M.card)

def isHermitianPosSemidef (d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ p q : Fin d, star (M p q) = M q p) ∧
    ∀ v : Fin d → ℂ, 0 ≤
      (∑ p : Fin d, ∑ q : Fin d, star (v p) * M p q * v q).re

def claim_1 : Prop :=
  ∀ (d : ℕ) (A : Fin d → Matrix (Fin d) (Fin d) ℂ),
    (∀ i : Fin d, isHermitianPosSemidef d (A i)) →
    (∀ i : Fin d, ∀ p q : Fin d, p ≠ q → A i p q = 0) →
    mixedCharPolyDef d A =
      matchingPolyDef d (fun i j => A i j j)

end Audit.A2678s32
