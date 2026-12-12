import Mathlib

set_option autoImplicit false

namespace Audit.A2678s23

def quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : ℂ :=
  Finset.sum Finset.univ (fun i => star (x i) * (Matrix.mulVec M x) i)

def IsPosSemidefMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Matrix.IsHermitian M ∧
    ∀ x : Fin n → ℂ, 0 ≤ (quadForm M x).re

def IsPosDefMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Matrix.IsHermitian M ∧
    ∀ x : Fin n → ℂ, x ≠ 0 → 0 < (quadForm M x).re

def IsRealStableBivariate (p : MvPolynomial (Fin 2) ℂ) : Prop :=
  (∀ z : Fin 2 → ℝ, (MvPolynomial.eval (fun i => (z i : ℂ)) p).im = 0) ∧
    ∀ z : Fin 2 → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval z p ≠ 0

def claim_1 : Prop :=
  ∀ (d : ℕ) (p : MvPolynomial (Fin 2) ℂ)
    (A B C : Matrix (Fin d) (Fin d) ℂ),
    IsRealStableBivariate p →
    MvPolynomial.totalDegree p = d →
    IsPosSemidefMat A →
    IsPosSemidefMat B →
    Matrix.IsHermitian C →
    ((∀ z : Fin 2 → ℂ,
        MvPolynomial.eval z p =
          Matrix.det ((z 0) • A + (z 1) • B + C)) ∨
     (∀ z : Fin 2 → ℂ,
        MvPolynomial.eval z p =
          -Matrix.det ((z 0) • A + (z 1) • B + C))) →
    (∀ x y : ℝ, 0 < x → 0 < y →
        IsPosDefMat ((x : ℂ) • A + (y : ℂ) • B)) ∧
    (∀ x y : ℝ, 0 < x → 0 < y →
        ¬ IsPosDefMat ((x : ℂ) • A + (y : ℂ) • B) →
        ∃ v : Fin d → ℂ, v ≠ 0 ∧
          Matrix.mulVec A v = 0 ∧ Matrix.mulVec B v = 0) ∧
    ((∃ v : Fin d → ℂ, v ≠ 0 ∧
        Matrix.mulVec A v = 0 ∧ Matrix.mulVec B v = 0) →
        MvPolynomial.totalDegree p < d)

end Audit.A2678s23
