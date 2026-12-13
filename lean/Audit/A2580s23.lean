import Mathlib

set_option autoImplicit false

namespace Audit.A2580s23

def hermitianMat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j : Fin d, M i j = star (M j i)

def posSemidefMat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  hermitianMat M ∧ ∀ v : Fin d → ℂ,
    0 ≤ (∑ i : Fin d, star (v i) * ∑ j : Fin d, M i j * v j).re ∧
    (∑ i : Fin d, star (v i) * ∑ j : Fin d, M i j * v j).im = 0

def posDefMat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  hermitianMat M ∧ ∀ v : Fin d → ℂ, v ≠ 0 →
    0 < (∑ i : Fin d, star (v i) * ∑ j : Fin d, M i j * v j).re ∧
    (∑ i : Fin d, star (v i) * ∑ j : Fin d, M i j * v j).im = 0

def realStableBivariate (p : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ z : Fin 2 → ℂ, (∀ i, 0 < (z i).im) →
    MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) p) ≠ 0

def claim_1 : Prop :=
  ∀ (d : ℕ) (p : MvPolynomial (Fin 2) ℝ) (A B C : Matrix (Fin d) (Fin d) ℂ),
    realStableBivariate p →
    MvPolynomial.totalDegree p = d →
    posSemidefMat A →
    posSemidefMat B →
    hermitianMat C →
    (MvPolynomial.map (algebraMap ℝ ℂ) p =
      Matrix.det (fun i j => MvPolynomial.C (A i j) * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (B i j) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (C i j)) ∨
     MvPolynomial.map (algebraMap ℝ ℂ) p =
      -Matrix.det (fun i j => MvPolynomial.C (A i j) * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (B i j) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (C i j))) →
    (∀ z1 z2 : ℝ, 0 < z1 → 0 < z2 → posDefMat ((z1 : ℂ) • A + (z2 : ℂ) • B)) ∧
    ((¬ ∀ z1 z2 : ℝ, 0 < z1 → 0 < z2 → posDefMat ((z1 : ℂ) • A + (z2 : ℂ) • B)) →
      ∃ v : Fin d → ℂ, v ≠ 0 ∧ (∀ i : Fin d, ∑ j : Fin d, A i j * v j = 0) ∧ (∀ i : Fin d, ∑ j : Fin d, B i j * v j = 0)) ∧
    ((∃ v : Fin d → ℂ, v ≠ 0 ∧ (∀ i : Fin d, ∑ j : Fin d, A i j * v j = 0) ∧ (∀ i : Fin d, ∑ j : Fin d, B i j * v j = 0)) →
      MvPolynomial.totalDegree p < d)

end Audit.A2580s23
