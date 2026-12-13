import Mathlib

set_option autoImplicit false

namespace Audit.A2568s23

noncomputable def bivariateDetPoly {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  Matrix.det (Matrix.of fun i j =>
    MvPolynomial.X (0 : Fin 2) * MvPolynomial.C (A i j) +
    MvPolynomial.X (1 : Fin 2) * MvPolynomial.C (B i j) +
    MvPolynomial.C (C i j))

def posSemidefMat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Matrix.IsHermitian M ∧
    ∀ v : Fin d → ℂ, ∃ r : ℝ, 0 ≤ r ∧
      (∑ i, star (v i) * (Matrix.mulVec M v) i) = (r : ℂ)

def posDefMat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Matrix.IsHermitian M ∧
    ∀ v : Fin d → ℂ, v ≠ 0 → ∃ r : ℝ, 0 < r ∧
      (∑ i, star (v i) * (Matrix.mulVec M v) i) = (r : ℂ)

def claim_1 : Prop :=
  ∀ (d : ℕ) (p : MvPolynomial (Fin 2) ℝ)
    (A B C : Matrix (Fin d) (Fin d) ℂ),
    p.totalDegree = d →
    (∀ z : Fin 2 → ℂ, (∀ i, 0 < (z i).im) →
      MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) p) ≠ 0) →
    Matrix.IsHermitian A → posSemidefMat A →
    Matrix.IsHermitian B → posSemidefMat B →
    Matrix.IsHermitian C →
    (MvPolynomial.map (algebraMap ℝ ℂ) p = bivariateDetPoly A B C ∨
      MvPolynomial.map (algebraMap ℝ ℂ) p = -bivariateDetPoly A B C) →
    (∀ z₁ z₂ : ℝ, 0 < z₁ → 0 < z₂ →
      posDefMat ((z₁ : ℂ) • A + (z₂ : ℂ) • B)) ∧
    (∀ z₁ z₂ : ℝ, 0 < z₁ → 0 < z₂ →
      ¬ posDefMat ((z₁ : ℂ) • A + (z₂ : ℂ) • B) →
      ∃ v : Fin d → ℂ, v ≠ 0 ∧ Matrix.mulVec A v = 0 ∧ Matrix.mulVec B v = 0) ∧
    (∀ v : Fin d → ℂ, v ≠ 0 → Matrix.mulVec A v = 0 → Matrix.mulVec B v = 0 →
      p.totalDegree < d)

end Audit.A2568s23
