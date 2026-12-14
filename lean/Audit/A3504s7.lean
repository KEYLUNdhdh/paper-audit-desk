import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s7

open MeasureTheory ProbabilityTheory

def EqualizedOdds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Yhat A Y : Ω → Fin 2) : Prop :=
  ∀ y : Fin 2,
    (P {ω | Yhat ω = 1 ∧ A ω = 0 ∧ Y ω = y}).toReal /
      (P {ω | A ω = 0 ∧ Y ω = y}).toReal =
    (P {ω | Yhat ω = 1 ∧ A ω = 1 ∧ Y ω = y}).toReal /
      (P {ω | A ω = 1 ∧ Y ω = y}).toReal

def EqualOpportunity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Yhat A Y : Ω → Fin 2) : Prop :=
  (P {ω | Yhat ω = 1 ∧ A ω = 0 ∧ Y ω = 1}).toReal /
    (P {ω | A ω = 0 ∧ Y ω = 1}).toReal =
  (P {ω | Yhat ω = 1 ∧ A ω = 1 ∧ Y ω = 1}).toReal /
    (P {ω | A ω = 1 ∧ Y ω = 1}).toReal

def DerivedFrom {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) (Ytilde : Ω → Fin 2) (R : Ω → ℝ) (A : Ω → Fin 2)
    (X : Ω → α) : Prop :=
  ∃ (U : Ω → ℝ) (f : ℝ → Fin 2 → ℝ → Fin 2),
    Measurable U ∧
    Measurable (fun p : ℝ × Fin 2 × ℝ => f p.1 p.2.1 p.2.2) ∧
    IndepFun U (fun ω => (X ω, R ω, A ω)) P ∧
    Ytilde = fun ω => f (R ω) (A ω) (U ω)

def IsBayesOptimalRegressor {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) (Rstar : Ω → ℝ) (X : Ω → α) (A Y : Ω → Fin 2) : Prop :=
  (∃ rstar : α → Fin 2 → ℝ,
    Measurable (fun p : α × Fin 2 => rstar p.1 p.2) ∧
    Rstar = fun ω => rstar (X ω) (A ω)) ∧
  ∀ r : α → Fin 2 → ℝ, Measurable (fun p : α × Fin 2 => r p.1 p.2) →
    ∫ ω, ((Y ω : ℝ) - Rstar ω) ^ 2 ∂P ≤
    ∫ ω, ((Y ω : ℝ) - r (X ω) (A ω)) ^ 2 ∂P

noncomputable def condKolmogorovDist {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (R R' : Ω → ℝ) (A Y : Ω → Fin 2) : ℝ :=
  ⨆ (a : Fin 2) (y : Fin 2) (t : Set.Icc (0 : ℝ) 1),
    |(P {ω | R ω > (t : ℝ) ∧ A ω = a ∧ Y ω = y}).toReal /
        (P {ω | A ω = a ∧ Y ω = y}).toReal -
      (P {ω | R' ω > (t : ℝ) ∧ A ω = a ∧ Y ω = y}).toReal /
        (P {ω | A ω = a ∧ Y ω = y}).toReal|

def IsOptimalEqualizedOdds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Ystar : Ω → Fin 2) (ℓ : Fin 2 → Fin 2 → ℝ) (A Y : Ω → Fin 2) : Prop :=
  Measurable Ystar ∧
  EqualizedOdds P Ystar A Y ∧
  ∀ Y' : Ω → Fin 2, Measurable Y' → EqualizedOdds P Y' A Y →
    ∫ ω, ℓ (Ystar ω) (Y ω) ∂P ≤ ∫ ω, ℓ (Y' ω) (Y ω) ∂P

def IsOptimalEqualOpportunity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Ystar : Ω → Fin 2) (ℓ : Fin 2 → Fin 2 → ℝ) (A Y : Ω → Fin 2) : Prop :=
  Measurable Ystar ∧
  EqualOpportunity P Ystar A Y ∧
  ∀ Y' : Ω → Fin 2, Measurable Y' → EqualOpportunity P Y' A Y →
    ∫ ω, ℓ (Ystar ω) (Y ω) ∂P ≤ ∫ ω, ℓ (Y' ω) (Y ω) ∂P

def claim_1 : Prop :=
  ∀ {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → α) (A Y : Ω → Fin 2)
    (Rhat Rstar : Ω → ℝ) (ℓ : Fin 2 → Fin 2 → ℝ),
    Measurable X →
    Measurable A →
    Measurable Y →
    Measurable Rhat →
    (∀ ω, Rhat ω ∈ Set.Icc (0 : ℝ) 1) →
    (∃ M : ℝ, ∀ a b : Fin 2, |ℓ a b| ≤ M) →
    IsBayesOptimalRegressor P Rstar X A Y →
    (∃ Ystar Yhat : Ω → Fin 2,
      IsOptimalEqualizedOdds P Ystar ℓ A Y ∧
      Measurable Yhat ∧
      EqualizedOdds P Yhat A Y ∧
      DerivedFrom P Yhat Rhat A X ∧
      ∫ ω, ℓ (Yhat ω) (Y ω) ∂P ≤
        ∫ ω, ℓ (Ystar ω) (Y ω) ∂P +
          2 * Real.sqrt 2 * condKolmogorovDist P Rhat Rstar A Y) ∧
    (∃ Ystar Yhat : Ω → Fin 2,
      IsOptimalEqualOpportunity P Ystar ℓ A Y ∧
      Measurable Yhat ∧
      EqualOpportunity P Yhat A Y ∧
      DerivedFrom P Yhat Rhat A X ∧
      ∫ ω, ℓ (Yhat ω) (Y ω) ∂P ≤
        ∫ ω, ℓ (Ystar ω) (Y ω) ∂P +
          2 * Real.sqrt 2 * condKolmogorovDist P Rhat Rstar A Y)

end Audit.A3504s7
