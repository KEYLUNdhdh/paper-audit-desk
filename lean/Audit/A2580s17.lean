import Mathlib

set_option autoImplicit false

namespace Audit.A2580s17

def outerStar {n : ℕ} (w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => w i * star (w j)

noncomputable def expectedOuterStar {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : MeasureTheory.Measure Ω) (v : Ω → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ∫ ω, v ω i * star (v ω j) ∂μ

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℂ) (v : Ω → Fin n → ℂ),
    Measurable v →
    (Set.range v).Finite →
    (∀ i j, MeasureTheory.Integrable (fun ω => v ω i * star (v ω j)) μ) →
    MeasureTheory.Integrable (fun ω => Matrix.det (A - outerStar (v ω))) μ →
    (∫ ω, Matrix.det (A - outerStar (v ω)) ∂μ) =
      Matrix.det (A + (0 : ℂ) • expectedOuterStar μ v) -
        deriv (fun t : ℂ => Matrix.det (A + t • expectedOuterStar μ v)) 0

end Audit.A2580s17
