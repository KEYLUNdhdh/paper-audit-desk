import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s4

open MeasureTheory ProbabilityTheory
noncomputable def DerivedPred {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X A Y R P : Ω → ℝ) : Prop :=
  ∃ (U : Ω → ℝ) (g : ℝ → ℝ → ℝ → ℝ), Measurable U ∧ IndepFun U (fun ω => (X ω, Y ω, A ω, R ω)) μ ∧ (∀ ω, 0 ≤ U ω ∧ U ω ≤ 1) ∧ P = (fun ω => g (R ω) (A ω) (U ω)) ∧ (∀ ω, P ω = 0 ∨ P ω = 1)
noncomputable def BayesRegressor {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X A Y R : Ω → ℝ) : Prop :=
  ∃ (f : ℝ → ℝ → ℝ), Measurable (fun ω => f (X ω) (A ω)) ∧ R = (fun ω => f (X ω) (A ω)) ∧ ∀ (g : ℝ → ℝ → ℝ), Measurable (fun ω => g (X ω) (A ω)) → (∫ ω, (Y ω - R ω) ^ 2 ∂μ) ≤ (∫ ω, (Y ω - g (X ω) (A ω)) ^ 2 ∂μ)
noncomputable def ObliviousProp {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y A : Ω → ℝ) (C : (Ω → ℝ) → Prop) : Prop :=
  ∀ (p q : Ω → ℝ), Measure.map (fun ω => (Y ω, A ω, p ω)) μ = Measure.map (fun ω => (Y ω, A ω, q ω)) μ → (C p ↔ C q)
noncomputable def claim_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X A Y R : Ω → ℝ) (ℓ : ℝ → ℝ → ℝ) (C : (Ω → ℝ) → Prop), BayesRegressor μ X A Y R → ObliviousProp μ Y A C → ∃ Ystar : Ω → ℝ, DerivedPred μ X A Y R Ystar ∧ C Ystar ∧ ∀ (Yhat : Ω → ℝ), (∃ (f : ℝ → ℝ → ℝ), Yhat = (fun ω => f (X ω) (A ω))) → (∀ ω, Yhat ω = 0 ∨ Yhat ω = 1) → C Yhat → (∫ ω, ℓ (Ystar ω) (Y ω) ∂μ) ≤ (∫ ω, ℓ (Yhat ω) (Y ω) ∂μ)

end Audit.A3504s4
