import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s1

noncomputable def condProbPred {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (P A Y : Ω → Fin 2) (a y : Fin 2) : ℝ :=
  (μ {ω | P ω = 1 ∧ A ω = a ∧ Y ω = y}).toReal / (μ {ω | A ω = a ∧ Y ω = y}).toReal

noncomputable def gammaVal {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (P A Y : Ω → Fin 2) (a : Fin 2) : ℝ × ℝ :=
  (condProbPred μ P A Y a 0, condProbPred μ P A Y a 1)

def equalizedOdds {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (P A Y : Ω → Fin 2) : Prop :=
  ∀ y : Fin 2, condProbPred μ P A Y 0 y = condProbPred μ P A Y 1 y

def equalOpportunity {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (P A Y : Ω → Fin 2) : Prop :=
  condProbPred μ P A Y 0 1 = condProbPred μ P A Y 1 1

def claim_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (A Y P : Ω → Fin 2),
    Measurable A → Measurable Y → Measurable P →
    (equalizedOdds μ P A Y ↔ gammaVal μ P A Y 0 = gammaVal μ P A Y 1) ∧
    (equalOpportunity μ P A Y ↔ (gammaVal μ P A Y 0).2 = (gammaVal μ P A Y 1).2)

end Audit.A3504s1
