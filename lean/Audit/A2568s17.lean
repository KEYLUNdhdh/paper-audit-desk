import Mathlib

set_option autoImplicit false

namespace Audit.A2568s17

def outerProd {n : ℕ} (w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => w i * star (w j)

noncomputable def expectedOuter {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (v : Ω → (Fin n → ℂ)) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => MeasureTheory.integral μ (fun ω => outerProd (v ω) i j)

def claim_1 : Prop :=
  ∀ (n : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℂ) (v : Ω → (Fin n → ℂ)),
    (∀ i j, MeasureTheory.Integrable (fun ω => outerProd (v ω) i j) μ) →
    MeasureTheory.Integrable (fun ω => Matrix.det (A - outerProd (v ω))) μ →
    MeasureTheory.integral μ (fun ω => Matrix.det (A - outerProd (v ω))) =
      (fun t : ℂ => Matrix.det (A + t • expectedOuter μ v)) 0 -
        deriv (fun t : ℂ => Matrix.det (A + t • expectedOuter μ v)) 0

end Audit.A2568s17
