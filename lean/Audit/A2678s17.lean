import Mathlib

set_option autoImplicit false

namespace Audit.A2678s17

def outerProd {n : ℕ} (w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => w i * star (w j)

noncomputable def expectedOuter {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (v : Ω → Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => MeasureTheory.integral μ (fun ω => v ω i * star (v ω j))

def claim_1 : Prop :=
  ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℂ) (v : Ω → Fin n → ℂ),
    (∀ i j, MeasureTheory.Integrable (fun ω => v ω i * star (v ω j)) μ) →
    MeasureTheory.Integrable (fun ω => (A - outerProd (v ω)).det) μ →
    MeasureTheory.integral μ (fun ω => (A - outerProd (v ω)).det) =
      (fun t : ℂ => (Matrix.of fun i j => A i j + t * expectedOuter μ v i j).det) 0 -
        deriv (fun t : ℂ => (Matrix.of fun i j => A i j + t * expectedOuter μ v i j).det) 0

end Audit.A2678s17
