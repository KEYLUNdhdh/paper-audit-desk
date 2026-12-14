import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2568s22

def IsRealStable2 (p : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ z₁ z₂ : ℂ, z₁.im > 0 → z₂.im > 0 →
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![z₁, z₂] p ≠ 0

def claim_1 : Prop :=
  ∀ (p : MvPolynomial (Fin 2) ℝ) (d : ℕ),
  IsRealStable2 p →
  MvPolynomial.totalDegree p = d →
  ∃ (A B C : Matrix (Fin d) (Fin d) ℝ),
    Matrix.PosSemidef A ∧
    Matrix.PosSemidef B ∧
    (∀ i j : Fin d, C i j = C j i) ∧
    ((∀ z₁ z₂ : ℂ,
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![z₁, z₂] p =
          Matrix.det (z₁ • A.map (algebraMap ℝ ℂ) +
                      z₂ • B.map (algebraMap ℝ ℂ) +
                      C.map (algebraMap ℝ ℂ))) ∨
     (∀ z₁ z₂ : ℂ,
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![z₁, z₂] p =
          -Matrix.det (z₁ • A.map (algebraMap ℝ ℂ) +
                       z₂ • B.map (algebraMap ℝ ℂ) +
                       C.map (algebraMap ℝ ℂ))))

end Audit.A2568s22
