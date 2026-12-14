import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s7

def condExpEq {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (Z : Ω → ℝ) (s : Set Ω) (v : ℝ) : Prop :=
  (μ s = 0 ∧ v = 0) ∨ (∫ ω in s, Z ω ∂μ) = v * (μ s).toReal

def condRateEq {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (q : Ω → ℝ) (A Y : Ω → Fin 2) (a y a' y' : Fin 2) : Prop :=
  ∃ v v', condExpEq μ q {ω | A ω = a ∧ Y ω = y} v ∧ condExpEq μ q {ω | A ω = a' ∧ Y ω = y'} v' ∧ v = v'

def isProbPredictor {Ω : Type} [MeasurableSpace Ω] (q : Ω → ℝ) : Prop :=
  Measurable q ∧ ∀ ω, 0 ≤ q ω ∧ q ω ≤ 1

def eqOdds {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (A Y : Ω → Fin 2) (q : Ω → ℝ) : Prop :=
  ∀ y : Fin 2, condRateEq μ q A Y 0 y 1 y

def eqOpp {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (A Y : Ω → Fin 2) (q : Ω → ℝ) : Prop :=
  condRateEq μ q A Y 0 1 1 1

def derivedPred {Ω : Type} [MeasurableSpace Ω] (R : Ω → ℝ) (A : Ω → Fin 2) (q : Ω → ℝ) : Prop :=
  ∃ p : ℝ → Fin 2 → ℝ, (∀ a : Fin 2, Measurable fun r => p r a) ∧ (∀ r a, 0 ≤ p r a ∧ p r a ≤ 1) ∧ ∀ ω, q ω = p (R ω) (A ω)

def expLossLe {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (ℓ : Fin 2 → Fin 2 → ℝ) (Y : Ω → Fin 2) (q r : Ω → ℝ) : Prop :=
  (∫ ω, (q ω * ℓ 1 (Y ω) + (1 - q ω) * ℓ 0 (Y ω)) ∂μ) ≤ ∫ ω, (r ω * ℓ 1 (Y ω) + (1 - r ω) * ℓ 0 (Y ω)) ∂μ

def expLossNear {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (ℓ : Fin 2 → Fin 2 → ℝ) (A Y : Ω → Fin 2) (R R' : Ω → ℝ) (q r : Ω → ℝ) : Prop :=
  (∫ ω, (q ω * ℓ 1 (Y ω) + (1 - q ω) * ℓ 0 (Y ω)) ∂μ) ≤
    (∫ ω, (r ω * ℓ 1 (Y ω) + (1 - r ω) * ℓ 0 (Y ω)) ∂μ) +
      2 * Real.sqrt 2 * sSup {z : ℝ | ∃ a y : Fin 2, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = |(if μ {ω | A ω = a ∧ Y ω = y} = 0 then 0 else (μ ({ω | A ω = a ∧ Y ω = y} ∩ {ω | R ω > t})).toReal / (μ {ω | A ω = a ∧ Y ω = y}).toReal) - (if μ {ω | A ω = a ∧ Y ω = y} = 0 then 0 else (μ ({ω | A ω = a ∧ Y ω = y} ∩ {ω | R' ω > t})).toReal / (μ {ω | A ω = a ∧ Y ω = y}).toReal)|}

def optimalEqOdds {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (ℓ : Fin 2 → Fin 2 → ℝ) (A Y : Ω → Fin 2) (q : Ω → ℝ) : Prop :=
  isProbPredictor q ∧ eqOdds μ A Y q ∧ ∀ r : Ω → ℝ, isProbPredictor r → eqOdds μ A Y r → expLossLe μ ℓ Y q r

def optimalEqOpp {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (ℓ : Fin 2 → Fin 2 → ℝ) (A Y : Ω → Fin 2) (q : Ω → ℝ) : Prop :=
  isProbPredictor q ∧ eqOpp μ A Y q ∧ ∀ r : Ω → ℝ, isProbPredictor r → eqOpp μ A Y r → expLossLe μ ℓ Y q r

def bayesOptimal {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α] (μ : MeasureTheory.Measure Ω) (X : Ω → α) (A Y : Ω → Fin 2) (Rstar : Ω → ℝ) : Prop :=
  Measurable Rstar ∧ (∀ ω, 0 ≤ Rstar ω ∧ Rstar ω ≤ 1) ∧
  ∃ rstar : α → Fin 2 → ℝ, (∀ ω, Rstar ω = rstar (X ω) (A ω)) ∧
    (∀ x a, condExpEq μ (fun ω => if Y ω = 1 then (1 : ℝ) else 0) {ω | X ω = x ∧ A ω = a} (rstar x a)) ∧
    ∀ g : α → Fin 2 → ℝ, Measurable (fun ω => g (X ω) (A ω)) →
      (∫ ω, ((if Y ω = 1 then (1 : ℝ) else 0) - Rstar ω) ^ 2 ∂μ) ≤
      ∫ ω, ((if Y ω = 1 then (1 : ℝ) else 0) - g (X ω) (A ω)) ^ 2 ∂μ

def claim_1 : Prop :=
  ∀ (Ω α : Type) [MeasurableSpace Ω] [MeasurableSpace α] (μ : MeasureTheory.Measure Ω),
    MeasureTheory.IsProbabilityMeasure μ →
    ∀ (X : Ω → α) (A Y : Ω → Fin 2) (Rhat Rstar : Ω → ℝ) (ℓ : Fin 2 → Fin 2 → ℝ),
      Measurable X → Measurable A → Measurable Y →
      Measurable Rhat ∧ (∀ ω, 0 ≤ Rhat ω ∧ Rhat ω ≤ 1) →
      bayesOptimal μ X A Y Rstar →
      (∃ B : ℝ, ∀ u v : Fin 2, |ℓ u v| ≤ B) →
      ((∃ qstar : Ω → ℝ, optimalEqOdds μ ℓ A Y qstar ∧
          ∃ qhat : Ω → ℝ, derivedPred Rhat A qhat ∧ eqOdds μ A Y qhat ∧
            expLossNear μ ℓ A Y Rhat Rstar qhat qstar) ∧
       (∃ qstar : Ω → ℝ, optimalEqOpp μ ℓ A Y qstar ∧
          ∃ qhat : Ω → ℝ, derivedPred Rhat A qhat ∧ eqOpp μ A Y qhat ∧
            expLossNear μ ℓ A Y Rhat Rstar qhat qstar))

end Audit.A3504s7
