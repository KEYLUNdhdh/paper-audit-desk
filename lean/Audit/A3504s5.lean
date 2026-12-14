import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s5

noncomputable def condProb2Fun2 {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (P C1 C2 : Ω → ℝ) (v c1 c2 : ℝ) : ℝ :=
  ((μ {ω | P ω = v ∧ C1 ω = c1 ∧ C2 ω = c2}) / (μ {ω | C1 ω = c1 ∧ C2 ω = c2})).toReal
def DerivedFromFun2 {Ω : Type} (Base A Pred : Ω → ℝ) : Prop :=
  ∃ (U : Ω → ℝ) (f : ℝ → ℝ → ℝ → ℝ), ∀ ω, Pred ω = f (Base ω) (A ω) (U ω)
def BinaryFun2 {Ω : Type} (P : Ω → ℝ) : Prop :=
  ∀ ω, P ω = 0 ∨ P ω = 1
noncomputable def EqualizedOddsFun2 {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (Pred A Y : Ω → ℝ) : Prop :=
  ∀ y : ℝ, y = 0 ∨ y = 1 → condProb2Fun2 μ Pred A Y 1 0 y = condProb2Fun2 μ Pred A Y 1 1 y
noncomputable def EqualOpportunityFun2 {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (Pred A Y : Ω → ℝ) : Prop :=
  condProb2Fun2 μ Pred A Y 1 0 1 = condProb2Fun2 μ Pred A Y 1 1 1
noncomputable def ExpectedLossFun2 {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (ℓ : ℝ → ℝ → ℝ) (Pred Y : Ω → ℝ) : ℝ :=
  ∫ ω, ℓ (Pred ω) (Y ω) ∂μ
def OptimalEqualizedOddsFun2 {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (ℓ : ℝ → ℝ → ℝ) (Pred A Y : Ω → ℝ) : Prop :=
  EqualizedOddsFun2 μ Pred A Y ∧ ∀ Q : Ω → ℝ, Measurable Q → BinaryFun2 Q → EqualizedOddsFun2 μ Q A Y → ExpectedLossFun2 μ ℓ Pred Y ≤ ExpectedLossFun2 μ ℓ Q Y
def OptimalEqualOpportunityFun2 {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (ℓ : ℝ → ℝ → ℝ) (Pred A Y : Ω → ℝ) : Prop :=
  EqualOpportunityFun2 μ Pred A Y ∧ ∀ Q : Ω → ℝ, Measurable Q → BinaryFun2 Q → EqualOpportunityFun2 μ Q A Y → ExpectedLossFun2 μ ℓ Pred Y ≤ ExpectedLossFun2 μ ℓ Q Y
def BayesOptimalRegressorFun2 {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (Y X A R : Ω → ℝ) : Prop :=
  Measurable R ∧ (∃ r : ℝ → ℝ → ℝ, ∀ ω, R ω = r (X ω) (A ω)) ∧ ∀ g : ℝ → ℝ → ℝ, (∫ ω, (Y ω - R ω) ^ 2 ∂μ) ≤ ∫ ω, (Y ω - g (X ω) (A ω)) ^ 2 ∂μ
noncomputable def claim_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (Y X A R : Ω → ℝ) (ℓ : ℝ → ℝ → ℝ),
    Measurable Y → Measurable X → Measurable A → BinaryFun2 Y → BinaryFun2 A → (∀ ω, 0 ≤ R ω ∧ R ω ≤ 1) → BayesOptimalRegressorFun2 μ Y X A R →
    (∃ Ystar : Ω → ℝ, Measurable Ystar → BinaryFun2 Ystar ∧ DerivedFromFun2 R A Ystar ∧ OptimalEqualizedOddsFun2 μ ℓ Ystar A Y) ∧
    (∃ Ystar : Ω → ℝ, Measurable Ystar → BinaryFun2 Ystar ∧ DerivedFromFun2 R A Ystar ∧ OptimalEqualOpportunityFun2 μ ℓ Ystar A Y)

end Audit.A3504s5
