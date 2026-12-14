import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2568s1

def IsHermitian (n : Type*) [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : Prop :=
  A = A.conjTranspose

def IsPosSemidef (n : Type*) [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : Prop :=
  ∀ v : n → ℂ, 0 ≤ (∑ i, ∑ j, star (v i) * A i j * v j).re

def IsRealStable (m d : ℕ) (p : MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ (z : Fin m → ℂ), (∀ i, 0 < (z i).im) → p.eval₂ (algebraMap ℂ ℂ) z ≠ 0) ∧
  (∀ s : Fin m →₀ ℕ, ∃ r : ℝ, p.coeff s = ↑r)

def claim_1 : Prop :=
  ∀ (m d : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℂ),
    (∀ i, IsHermitian (Fin d) (A i)) →
    (∀ i, IsPosSemidef (Fin d) (A i)) →
    IsRealStable m d
      (MvPolynomial.map (algebraMap ℂ ℂ)
        (Matrix.det (∑ i : Fin m,
          MvPolynomial.X (R := ℂ) i •
            Matrix.map (A i) (algebraMap ℂ (MvPolynomial (Fin m) ℂ)))))

end Audit.A2568s1
